import Std
namespace Twenty
inductive Tree where
 | a | b | fork (l r : Tree)
open Tree
def size : Tree → Nat
 | a | b => 1
 | fork l r => size l + size r

def op (i j : Nat) : Nat := if j == 2 then i else if i == 2 then 1-j else 2
def mem (mask i : Nat) := mask.testBit i

def rect (x y : Nat) := (List.range 9).foldl (fun m i =>
 if mem x (i/3) && mem y (i%3) then m + 2^i else m) (0:Nat)
def allowed (k : Nat) := (List.range 9).foldl (fun m i =>
 if mem k (op (i/3) (i%3)) then m + 2^i else m) (0:Nat)

-- Exact maximum for a binary node, over all 49 nonempty rectangles.
def merge (v w : Array Nat) : Array Nat := Id.run do
  let mut boxes := #[]
  for x in [1:8] do
    for y in [1:8] do
      boxes := boxes.push (rect x y, v[x]! * w[y]!)
  let mut best : Array Nat := #[0]
  for m in [1:512] do
    let mut high := 0
    for (mask,val) in boxes do
      if mask &&& m == mask then high := max high (val + best[m-mask]!)
    best := best.push high
  return (Array.range 8).map fun k => best[allowed k]!

def seed (x y : Nat) : Array Nat :=
  let z := 87605691786921300
  #[0,x,y,x+y,z,x+z,y+z,10^17]
def binary : Tree → Array Nat
 | a => seed 5169279950159953 7073751510745199
 | b => seed 7073751510745199 5169279950159953
 | fork l r => merge (binary l) (binary r)

def verify (l m r : Tree) (k : Nat) (rows : List (Nat × Nat × Nat))
    (old new : Nat) : Bool := Id.run do
  let x := binary l
  let y := binary m
  let z := binary r
  if size l + size m + size r != 20 || (merge (merge x y) z)[k]! != old then return false
  for i in [:3] do
    for j in [:3] do
      for h in [:3] do
        let n := (rows.filter fun (u,v,w) => mem u i && mem v j && mem w h).length
        if n != (if mem k (op (op i j) h) then 1 else 0) then return false
  let mut total := 0
  for (u,v,w) in rows do
    if u == 0 || v == 0 || w == 0 || u > 7 || v > 7 || w > 7 then return false
    total := total + x[u]! * y[v]! * z[w]!
  return total == new && old < new

theorem actual : verify (fork (fork (fork (fork (fork (fork (fork a b) b) b) b) b) b) b) (fork b a) (fork (fork (fork (fork (fork b b) b) b) (fork b a)) (fork (fork b a) (fork a b))) 6 [(4, 4, 5), (2, 4, 7), (7, 2, 1), (7, 1, 5), (1, 2, 4), (1, 4, 1), (1, 4, 2), (2, 2, 4), (4, 1, 2), (4, 2, 2)]
  7369454718561857525229588400268666627723482178318782481804588205385733492673062234708198152478684386039684754663492975320224558507133867883995852571287991904837761744259852425507255795762519704780161015745793572733367656984898056608024614694540693589232871731718463518164117324057155615191188099307076176465687564968540016740091310911782912
  7372839965445378833356932120646145444163864847080198895439232012025788653071093772865447352899668842472869910879409048654243233691397312383519626239830623642226865028041852303517315949224985141601680381329244933558065681170518089826537824612356078759831383456892899757257058239532871266118508436806695768115537294056673327041885118148902912 = true := by native_decide
#print axioms actual

theorem winner5 : verify (fork (fork (fork b a) a) (fork b (fork (fork (fork b a) a) a))) (fork a b) (fork a (fork (fork (fork b (fork (fork a (fork b a)) b)) (fork b (fork b b))) a)) 5 [(4, 4, 6), (1, 4, 7), (7, 2, 6), (7, 1, 2), (1, 1, 4), (2, 1, 4), (2, 4, 1), (2, 4, 2), (4, 1, 1), (4, 2, 1)]
  7606255221665200747134365469445429254160099643244646073555407319455267821246307592387722992131577751670290656154334745024028696719948751936035715610379790583612953772955680299300041112060123570521151078114527374139683793768541041981645772984342042661937962191841618985745834173135940455591686573393846740715917557932717145101875136025329664
  7611295194214579949099298165606375896864286754644148936918314655219552893716648893068282719258656885923725318921354465136648691910658596782678523745188129877268363850557016762341124696676998294834762369498665789605240193408126986049636217437721240212907048525753140818473102192512289245453272720270969618937642563705453046400936691225329664 = true := by native_decide
#print axioms winner5

end Twenty
