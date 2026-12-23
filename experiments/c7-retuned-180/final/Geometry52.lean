import Iter52
namespace Iter52
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def eachPair {α : Type} (b : α → α → Bool) : List α → Bool
  | [] => true
  | x::xs => xs.all (b x) && eachPair b xs

def sep5 (x y : N) := !near x y
def valid5 (xs : List N) := !xs.isEmpty && xs.all (· < 16807) && eachPair sep5 xs
def alphabet := "*BHVTIGXLJRKYZWNADPQ".toList
def edges (s : String) := (s.splitOn " ").map fun v => (v.toList[0]!,v.toList[1]!)
def plain := edges "BH BV NH NV NA ND AD AH DV"
def full := edges "BH BV TH TV TI TG IG IH GV IX XV JH KV JG KI JK LH LR LI LV RI RV GL JR KL YH YK YR YZ YW ZH ZV ZK ZR WV"
def gap (e : List (Char × Char)) (a b : Char) := e.contains (a,b) || e.contains (b,a)
def seedsOK : Bool :=
  seed.toList.map List.length == [359,322,19,26,8,8] &&
  [false,true].all fun flip =>
    let b := seed[0]!
    let n := seed[1]!
    let a := seed[if flip then 3 else 2]!
    let d := seed[if flip then 2 else 3]!
    let h := seed[if flip then 5 else 4]!
    let v := seed[if flip then 4 else 5]!
    let bank := #[[],b,h,v,n,a,d,n++d,n,n++a,d,d,a,n,n++d,n,a,d]
    (bank.toList.drop 1).all valid5 &&
      (plain++full).all fun (x,y) =>
        bank[alphabet.idxOf x]!.all fun u => bank[alphabet.idxOf y]!.all (sep5 u)

def ordinary : List (Char × String) :=
  [('B',"BB HD VA DV AH"),('H',"HN NV"),('V',"VN NH"),('N',"NN AA AD DA DD"),('A',"AN ND"),('D',"DN NA")]
def privateRules (s r renew : Bool) : List (Char × String) :=
  let p := if s then "PG" else "NG"
  let q := if s then "QG" else "AG DG"
  let u := if r then "PI" else "NI"
  let w := if r then "QI" else "AI DI"
  let z := if renew then "ZT QG" else "ZT AG DG"
  [('B',"BB HG VI DV AH"),('H',"HT NV"),('V',"VT NH"),('I',"IT "++p),('G',"GT "++u),
   ('T',"TT "++q++" "++w),('X',"XT "++q++" *I"),('L',"LT "++q),('R',"RT *I"),
   ('J',"JT *G"),('K',"KT *I"),('Y',if renew then "YT PG" else "YT NG"),('Z',z),('W',z++" KT *I")]
def inspect (rules : List (Char × String)) (left right : List (Char × Char)) :=
  let ok := fun (x y : Char × Char) => gap left x.1 y.1 || gap right x.2 y.2
  let parts := fun k => edges ((rules.lookup k).getD "")
  rules.all (fun r => eachPair ok (parts r.1)) &&
    right.all fun (x,y) => (rules.lookup x).isSome && (rules.lookup y).isSome &&
      (parts x).all fun a => (parts y).all (ok a)
def promote (c : Char) := match c with
 | 'N' => 'T'
 | 'A' => 'I'
 | 'D' => 'G'
 | c => c
def lawsOK :=
  inspect ordinary plain plain &&
  inspect ((privateRules false false false).map fun (x,w) => (x,w.map promote)) full full &&
  [false,true].all fun s => [false,true].all fun r => [false,true].all fun h =>
    inspect (privateRules s r h) (full++plain++edges "PQ QN") full

abbrev Table := Array (Array Bool)
def separated (t : Table) (x y : N) : Bool :=
  if x<12 || y<12 || x==y then false else t[max x y]![min x y]!
def pubTest : Option (Table × Vec) := Id.run do
  let mut widths := (List.range 12).reverse.map (·+1) |>.toArray
  let mut matrix : Table := Array.replicate 12 #[]
  let mut nodes : Array (List N) := Array.replicate 12 []
  for l in publicData do
    let isLeaf := l.head! == 1
    let xs := l.tail
    let parts := pairs xs
    let safe := fun (x y : N × N) => separated matrix x.1 y.1 || separated matrix x.2 y.2
    let mut size := 1
    if isLeaf then
      if !valid5 xs then return none
    else
      if parts.isEmpty || xs.length%2 != 0 || !xs.all (fun a => a < widths.size) then return none
      let (a,b) := parts.head!
      if !parts.all (fun (u,v) => widths[u]! == widths[a]! && widths[v]! == widths[b]!) then return none
      if !eachPair safe parts then return none
      size := widths[a]! + widths[b]!
    let mut row := Array.replicate widths.size false
    for j in [12:widths.size] do
      if widths[j]! == size then
        let ys := nodes[j]!
        let sep := if isLeaf then xs.all (fun x => ys.all (sep5 x))
                   else parts.all (fun x => (pairs ys).all (safe x))
        row := row.set! j sep
    widths := widths.push size
    nodes := nodes.push xs
    matrix := matrix.push row
  return some (matrix,widths)

def rowGap (x y : List N) :=
  x.length == y.length && (x.zip y).any fun (a,b) => gap full alphabet[a]! alphabet[b]!
def geometryOK : Bool := Id.run do
  let some (tab,ws) := pubTest | return false
  if ws.size != 4069 || rows.length != 180 || !masses.all (fun x => x.size==3) then return false
  for r in rows do
    if r.length<3 || r[0]!>=11 || r[1]!+12>=ws.size then return false
    if ws[r[1]!+12]! != r[0]!+1 || !(r.drop 2).all (· < 15) then return false
  let valid := eachPair (fun a b => a[0]! != b[0]! || separated tab (a[1]!+12) (b[1]!+12) ||
    rowGap (a.drop 2) (b.drop 2)) rows
  let last := tagged 5
  return valid && last.length==18 && last.all (fun w => w.length==3 && w.all (· < 15) &&
    w.any (· != 0)) && eachPair rowGap last
end Iter52

namespace Iter52
/-- Fields: width, valid as left spine, valid as purely ordinary. -/
structure Shape where
  width : Nat
  spine : Bool
  ordinary : Bool
deriving Inhabited

def scheduleOK : Bool := Id.run do
  let mut types : Array Shape := #[]
  for v in tagged 7 do
    match v with
    | [k] =>
      if k>1 then return false
      types := types.push ⟨1,true,true⟩
    | 2::l::r::bits =>
      if l>=types.size || r>=types.size then return false
      let x := types[l]!
      let y := types[r]!
      if bits.isEmpty then
        types := types.push ⟨x.width+y.width,false,false⟩
      else
        if bits.length != 2 || !bits.all (· ≤ 1) || !x.spine then return false
        let usePrior := bits.contains 1
        if usePrior && x.width>11 then return false
        types := types.push ⟨x.width+y.width,y.ordinary,!usePrior && x.ordinary && y.ordinary⟩
    | _ => return false
  let tabs := tagged 4
  if tabs.length%11 != 0 then return false
  let mut rounds := 0
  for j in [:tabs.length/11] do
    let block := (tabs.drop (11*j)).take 11
    let n := block.head!.head!
    if n==0 then return false
    rounds := rounds+n
    for i in [:11] do
      let b := block[i]!
      if b[0]? != some n || b[1]? != some i || b.length<3 then return false
      if !(b.drop 2).all (· < types.size) then return false
      let group := rows.filter (fun x => x.head? == some i)
      if group.isEmpty || !group.all (fun x => x.length==b.length) then return false
  let last := tagged 6
  return rounds==51 && last.length==1 && last.head!.all (· < types.size) &&
    last.head!.map (fun i => types[i]!.width) == [15,18,22]
end Iter52
