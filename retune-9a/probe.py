import verify_c9a_v2 as v
from pathlib import Path
from fractions import Fraction
import sys,pickle
rate=sys.argv[1]
count=v.Counting(rate)
layout=v.read_pinned_json('layout_v2.json')
data=v.read_pinned_data(v.HERE/'data')
seed,sides,base=v.side_codes(data,v.read_pinned_json('mira_sides.json'),count,v.read_pinned_json('side_patch.json'))
tables=v.batch_weights(base,count,v.batch_lists(layout))
anc,blk=v.coefficients(seed,sides,layout,count,{k:tables[(k,)*4] for k in v.ANCHOR_WIDTHS})
pickle.dump((rate,layout,tables,anc,blk),open('raw.pkl','wb'))
print(len(blk),len(layout['rows']),len(tables),len(layout['right']))
