"""Power-series integration with explicit absolute tails for branch paths."""
from math import prod

from flint import acb, acb_poly, arb, arb_poly, ctx, fmpq


def inverse_root_moments(polynomial, absolute, mode):
    """Stream coefficients, certify their residual and integrate both moments."""
    precision=ctx.prec
    decay=(-absolute.log()/arb(2).log()).lower()
    n=max(100,int(((precision+10)/decay).upper().ceil().unique_fmpz()))
    tail=32*(n+1)**5*absolute**n
    assert tail<arb(2)**(-precision+180)
    shrink=max(0,int((decay*512).floor().unique_fmpz())-1)
    degree=len(polynomial)-1
    kind=acb if isinstance(polynomial[0],acb) else arb
    moments=[kind(0),kind(0)]
    residual=arb(0)
    weight=arb.pi()
    recent=[kind(1)]
    try:
        for j in range(n):
            if j:
                ctx.prec=max(160,precision-j*shrink//512)
                numerator=sum((2*j-k)*polynomial[k]*recent[-k]
                              for k in range(1,min(j,degree)+1))
                proposed=-numerator/(2*j)
                coeff=proposed.mid()
                radius=proposed.real.rad()+proposed.imag.rad() if kind is acb else proposed.rad()
                recent.append(coeff)
                if len(recent)>degree:
                    del recent[0]
                ctx.prec=precision
                residual+=radius
            else:
                coeff=recent[0]
            if mode=='cheb':
                if j%2:
                    weight*=(fmpq(j,j+1))
                moments[j%2]+=weight*coeff
            elif mode in ('start','end'):
                moments[0]+=2*coeff/(2*j+1)
                moments[1]+=2*coeff/(2*j+3)
            elif j%2:
                moments[1]+=2*coeff/(j+2)
            else:
                moments[0]+=2*coeff/(j+1)
    finally:
        ctx.prec=precision
    # If D is the polynomial of midpoint coefficients and P is the factor
    # polynomial, the residual of 2P D'+P'D has coefficients at most
    # 2j times the recorded radius. With C=P^(-1/2), the coefficient errors
    # below the cutoff come from C*integral(C*(2P D'+P'D)/2).  The l1 norm of
    # C is at most 8 (six factors, rho <= 1/2), and integration divides by
    # an index at least j. Each weight has total mass at most 4.
    error=tail+256*residual
    assert error<arb(2)**(-precision+210)
    ball=arb(0,error)
    if kind is acb:
        ball=acb(ball,ball)
    return moments[0]+ball,moments[1]+ball


def moments_approx(factors, mode):
    """Moments of prod (1+a*t)^(-1/2), with a certified tail."""
    absolute = max(abs(a).upper() for a in factors)
    if absolute > arb(1)/2:
        return None
    polynomial=prod(acb_poly([1,a]) for a in factors)
    return inverse_root_moments(polynomial.coeffs(),absolute,mode)


def branch_moments(factors, derivative, scale, *, start_singular, end_singular):
    """Compute ∫(1,z(t)) / sqrt(factors), with z(t) affine."""
    zero, one = fmpq(0), fmpq(1)
    work = [(zero,one)]
    total_0,total_1 = acb(0),acb(0)
    while work:
        left,right = work.pop()
        if left==0 and right==1 and start_singular and end_singular:
            center = step = fmpq(1,2)
            mode = 'cheb'
            halves = True,True
        elif left==0 and start_singular:
            center,step=zero,right
            mode = 'start'
            halves = True,False
        elif right==1 and end_singular:
            center,step=one,left-1
            mode = 'end'
            halves = False,True
        else:
            center,step=(left+right)/2,(right-left)/2
            mode = 'regular'
            halves = False,False
        z = derivative[0]+derivative[1]*center
        dz = derivative[1]*step
        branch_specs = [(z-r,dz,rot) for r,rot in factors]
        if start_singular and not halves[0]:
            branch_specs.append((acb(center),acb(step),acb(1)))
        if end_singular and not halves[1]:
            branch_specs.append((acb(1-center),acb(-step),acb(1)))
        args = [s/c for c,s,_ in branch_specs]
        result = moments_approx(args,mode)
        if result is None:
            midpoint=(left+right)/2
            work.append((midpoint,right))
            work.append((left,midpoint))
            continue
        base = scale / prod((c*rot).sqrt()/rot.sqrt() for c,_,rot in branch_specs)
        if mode in ('start','end'):
            base *= abs(arb(step)).sqrt()
        elif mode == 'regular':
            base *= step
        i0,i1=result
        total_0 += base*i0
        total_1 += base*(z*i0+dz*i1)
    return total_0,total_1


def rational_real_moments(coefficients, roots, start, end):
    """Integrate w^-1 and z*w^-1 along a positive real branch, w^2=f(z)."""
    if start == end:
        return arb(0), arb(0)
    delta = end-start
    work = [(fmpq(0), fmpq(1))]
    sum0, sum1 = arb(0), arb(0)
    while work:
        left, right = work.pop()
        mid = (left+right)/2
        x0, dx = start+delta*mid, delta*(right-left)/2
        absolute = max((abs(dx)/abs(x0-root)).upper() for root in roots)
        if absolute > arb(1)/2:
            work.extend([(mid,right),(left,mid)])
            continue
        affine = arb_poly([x0,dx])
        poly = arb_poly([0])
        for coefficient in reversed(coefficients):
            poly = poly*affine+coefficient
        constant = poly[0]
        assert constant>0
        # Normalize the constant term to exact 1. The zeroth coefficient is
        # evaluated separately to avoid cancellation in the power series.
        i0,i1=inverse_root_moments([arb(1)]+[c/constant for c in poly.coeffs()[1:]],absolute,'regular')
        scale = dx/constant.sqrt()
        sum0 += scale*i0
        sum1 += scale*(x0*i0+dx*i1)
    return sum0,sum1
