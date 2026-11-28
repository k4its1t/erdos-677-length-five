import json
from pathlib import Path
from urllib.request import Request, urlopen
import sys

for filename in sys.argv[1:]:
    source = Path(filename)
    request = Request('https://calculator.magma-maths.org/execute',
                      data=json.dumps({'code':source.read_text()}).encode(),
                      headers={'Content-Type':'application/json','User-Agent':'Mozilla/5.0'})
    try:
        with urlopen(request,timeout=82) as res:
            result=json.load(res)
    except Exception as exc:
        result={'failure':str(exc)}
    source.with_suffix('.json').write_text(json.dumps(result,indent=2)+'\n')
    print(source.name,result,flush=True)
