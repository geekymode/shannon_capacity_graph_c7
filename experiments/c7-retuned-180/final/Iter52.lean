import Std
namespace Iter52
set_option maxRecDepth 5000
set_option maxHeartbeats 4000000
abbrev N := Nat
abbrev Vec := Array Nat
def scale : N := 10^60
def num : N := 325885758539609
def den : N := 100000000000000
def unit5 := scale * den^5 / num^5
def mul (x y : N) := x*y/scale
def data : List (List Nat) :=
  ((include_str "data.txt").splitOn "\n").filterMap fun s =>
    if s == "" then none else some ((s.splitOn " ").map String.toNat!)
def tagged (n : Nat) := data.filterMap fun l =>
  if l.head? == some n then some l.tail else none
def seed := (tagged 0).toArray
def near (x y : N) : Bool :=
  [1,7,49,343,2401].all fun k =>
    let a := (x/k + 7 - (y/k)%7)%7
    a == 0 || a == 1 || a == 6
def free : Vec := #[0,0,scale]
def leaf (xs : List N) : Vec := Id.run do
  let mut w := #[0,0,0]
  for x in xs do
    let e := seed[1]!.any (near x)
    let o := seed[2]!.any (near x) || seed[3]!.any (near x)
    if !e && !o then return #[]
    let k := if e then (if o then 2 else 0) else 1
    w := w.modify k (· + unit5)
  return w
def pairs (l : List N) : List (N × N) :=
  match l with
  | x::y::xs => (x,y)::pairs xs
  | _ => []
def mix (a b : Vec) : Vec := Id.run do
  let mut z := #[0,0,0]
  for i in [:3] do
    for j in [:3] do
      let k := if i==2 || j==2 then 2 else (i+j)%2
      z := z.modify k (· + mul a[i]! b[j]!)
  return z
def publicData := data.filter (fun l => l.head? == some 1 || l.head? == some 2)
def masses : Array Vec := Id.run do
  let mut vs := Array.replicate 12 free
  for l in publicData do
    if l.head! == 1 then vs := vs.push (leaf l.tail)
    else
      let mut w := #[0,0,0]
      for (a,b) in pairs l.tail do
        w := Array.zipWith (· + ·) w (mix vs[a]! vs[b]!)
      vs := vs.push w
  return vs
def parity (k : N) : N × N :=
  let t := (List.replicate k unit5).foldl mul scale
  ((367^k+277^k)/2*t, (367^k-277^k)/2*t)
abbrev PQ := Array (N × N)
def base (flip : Bool) : Vec :=
  let v := fun i => (seed[i]!).length * unit5
  let i := v (if flip then 3 else 2)
  let g := v (if flip then 2 else 3)
  let n := v 1
  #[scale,v 0,v 4,v 5,n,i,g,n+g,n,n+i,g,g,i,n,n+g]
def join (u v : Vec) (k : N) (bits : List N) (pq : PQ) : Vec :=
  let (a,b) := if bits.isEmpty then (u[4]!,u[5]!+u[6]!) else parity k
  let (p,q) := if bits.head? == some 1 then pq[k-1]! else (a,b)
  let (s,t) := if bits[1]? == some 1 then pq[k-1]! else (a,b)
  let (y,z) := if k>5 then (p,q) else (a,b)
  let B := mul u[1]! v[1]! + mul u[2]! v[6]! + mul u[3]! v[5]! + mul b v[2]!
  let H := mul u[2]! v[4]! + mul a v[3]!
  let T := mul u[4]! v[4]! + mul q v[6]! + mul t v[5]!
  let I := mul u[5]! v[4]! + mul p v[6]!
  let G := mul u[6]! v[4]! + mul s v[5]!
  let L := mul u[8]! v[4]! + mul q v[6]!
  let J := mul u[9]! v[4]! + v[6]!
  let R := mul u[10]! v[4]! + v[5]!
  let Y := mul u[12]! v[4]! + mul y v[6]!
  let Z := mul u[13]! v[4]! + mul z v[6]!
  #[scale,B,H,H,T,I,G,L+R,L,J,R,R,Y,Z,Z+R]
def trees (pq : PQ) : Array Vec := Id.run do
  let mut vs : Array Vec := #[]
  let mut ks : Array Nat := #[]
  for l in tagged 7 do
    match l with
    | [a] => vs := vs.push (base (a==1)); ks := ks.push 1
    | _::x::y::bs =>
      vs := vs.push (join vs[x]! vs[y]! ks[x]! bs pq)
      ks := ks.push (ks[x]!+ks[y]!)
    | _ => return #[]
  return vs
def term (ts : Array Vec) (ids labels : List N) :=
  (ids.zip labels).foldl (fun r (i,j) => mul r ts[i]![j]!) scale
def rows := tagged 3
def step (pq : PQ) (tab : List (List N)) : PQ := Id.run do
  let ts := trees pq
  let mut out : PQ := #[]
  for l in tab do
    let mut a := 0
    let mut b := 0
    for r in rows do
      if r[0]! == l[1]! then
        let f := term ts (l.drop 2) (r.drop 2)
        let w := masses[r[1]!+12]!
        a := a + mul f (w[0]!+w[2]!)
        b := b + mul f w[1]!
    out := out.push (a,b)
  return out
def iterate : N × PQ := Id.run do
  let mut q := ((List.range 11).map (fun k => parity (k+1))).toArray
  let mut n := 0
  let tabs := tagged 4
  for i in [:tabs.length/11] do
    let tab := (tabs.drop (11*i)).take 11
    for _ in [:tab.head![0]!] do
      q := step q tab
      n := n+1
  return (n,q)
def terminal := trees iterate.2
def run : N × N :=
  let ts := terminal
  (iterate.1,((tagged 5).map (term ts (tagged 6).head!)).sum)
end Iter52
