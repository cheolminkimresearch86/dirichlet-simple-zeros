module

public import W10CGLData

@[expose] public section

namespace W10CGL
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def pcAdd : List Int → List Int → List Int
  | [], ys => ys
  | xs, [] => xs
  | x::xs, y::ys => (x+y)::pcAdd xs ys

def pcScale (c : Int) (p : List Int) : List Int := p.map (c * ·)

def pcMul : List Int → List Int → List Int
  | [], _ => []
  | x::xs, p =>
      let tail := pcMul xs p
      pcAdd (pcScale x p) (if tail.isEmpty then [] else 0 :: tail)

def rowCombination : List Int → List (List Int) → List Int
  | x::xs, p::ps => pcAdd (pcScale x p) (rowCombination xs ps)
  | _, _ => []

def atEntry (i j : Nat) : Int := ((((matrix[i]?).getD [])[j]?).getD 0)

def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * fact n

def lagMember (i k : Nat) : Bool :=
  let a := (((lag[i]?).getD [])[k]?).getD 0
  a * (4^(i-k) * fact i * fact (i-k) * fact (2*k) : Nat) ==
    (-1 : Int)^k * lagDen * fact (2*i)

theorem radius_positive : 0 < radiusNum ∧ 0 < radiusDen := by decide +kernel

theorem dimensions : matrix.length = 41 ∧ matrix.all (fun r => r.length == 41) = true :=
  by decide +kernel

theorem degrees : PCoeffs.length = 81 ∧ QLCoeffs.length = 82 ∧ QUCoeffs.length = 82 :=
  by decide +kernel
theorem symmetricRow0 : (List.range 41).all (fun j => atEntry 0 j == atEntry j 0) = true := by decide +kernel
theorem laguerreRow0 : (List.range 1).all (lagMember 0) = true := by decide +kernel
theorem symmetricRow1 : (List.range 41).all (fun j => atEntry 1 j == atEntry j 1) = true := by decide +kernel
theorem laguerreRow1 : (List.range 2).all (lagMember 1) = true := by decide +kernel
theorem symmetricRow2 : (List.range 41).all (fun j => atEntry 2 j == atEntry j 2) = true := by decide +kernel
theorem laguerreRow2 : (List.range 3).all (lagMember 2) = true := by decide +kernel
theorem symmetricRow3 : (List.range 41).all (fun j => atEntry 3 j == atEntry j 3) = true := by decide +kernel
theorem laguerreRow3 : (List.range 4).all (lagMember 3) = true := by decide +kernel
theorem symmetricRow4 : (List.range 41).all (fun j => atEntry 4 j == atEntry j 4) = true := by decide +kernel
theorem laguerreRow4 : (List.range 5).all (lagMember 4) = true := by decide +kernel
theorem symmetricRow5 : (List.range 41).all (fun j => atEntry 5 j == atEntry j 5) = true := by decide +kernel
theorem laguerreRow5 : (List.range 6).all (lagMember 5) = true := by decide +kernel
theorem symmetricRow6 : (List.range 41).all (fun j => atEntry 6 j == atEntry j 6) = true := by decide +kernel
theorem laguerreRow6 : (List.range 7).all (lagMember 6) = true := by decide +kernel
theorem symmetricRow7 : (List.range 41).all (fun j => atEntry 7 j == atEntry j 7) = true := by decide +kernel
theorem laguerreRow7 : (List.range 8).all (lagMember 7) = true := by decide +kernel
theorem symmetricRow8 : (List.range 41).all (fun j => atEntry 8 j == atEntry j 8) = true := by decide +kernel
theorem laguerreRow8 : (List.range 9).all (lagMember 8) = true := by decide +kernel
theorem symmetricRow9 : (List.range 41).all (fun j => atEntry 9 j == atEntry j 9) = true := by decide +kernel
theorem laguerreRow9 : (List.range 10).all (lagMember 9) = true := by decide +kernel
theorem symmetricRow10 : (List.range 41).all (fun j => atEntry 10 j == atEntry j 10) = true := by decide +kernel
theorem laguerreRow10 : (List.range 11).all (lagMember 10) = true := by decide +kernel
theorem symmetricRow11 : (List.range 41).all (fun j => atEntry 11 j == atEntry j 11) = true := by decide +kernel
theorem laguerreRow11 : (List.range 12).all (lagMember 11) = true := by decide +kernel
theorem symmetricRow12 : (List.range 41).all (fun j => atEntry 12 j == atEntry j 12) = true := by decide +kernel
theorem laguerreRow12 : (List.range 13).all (lagMember 12) = true := by decide +kernel
theorem symmetricRow13 : (List.range 41).all (fun j => atEntry 13 j == atEntry j 13) = true := by decide +kernel
theorem laguerreRow13 : (List.range 14).all (lagMember 13) = true := by decide +kernel
theorem symmetricRow14 : (List.range 41).all (fun j => atEntry 14 j == atEntry j 14) = true := by decide +kernel
theorem laguerreRow14 : (List.range 15).all (lagMember 14) = true := by decide +kernel
theorem symmetricRow15 : (List.range 41).all (fun j => atEntry 15 j == atEntry j 15) = true := by decide +kernel
theorem laguerreRow15 : (List.range 16).all (lagMember 15) = true := by decide +kernel
theorem symmetricRow16 : (List.range 41).all (fun j => atEntry 16 j == atEntry j 16) = true := by decide +kernel
theorem laguerreRow16 : (List.range 17).all (lagMember 16) = true := by decide +kernel
theorem symmetricRow17 : (List.range 41).all (fun j => atEntry 17 j == atEntry j 17) = true := by decide +kernel
theorem laguerreRow17 : (List.range 18).all (lagMember 17) = true := by decide +kernel
theorem symmetricRow18 : (List.range 41).all (fun j => atEntry 18 j == atEntry j 18) = true := by decide +kernel
theorem laguerreRow18 : (List.range 19).all (lagMember 18) = true := by decide +kernel
theorem symmetricRow19 : (List.range 41).all (fun j => atEntry 19 j == atEntry j 19) = true := by decide +kernel
theorem laguerreRow19 : (List.range 20).all (lagMember 19) = true := by decide +kernel
theorem symmetricRow20 : (List.range 41).all (fun j => atEntry 20 j == atEntry j 20) = true := by decide +kernel
theorem laguerreRow20 : (List.range 21).all (lagMember 20) = true := by decide +kernel
theorem symmetricRow21 : (List.range 41).all (fun j => atEntry 21 j == atEntry j 21) = true := by decide +kernel
theorem laguerreRow21 : (List.range 22).all (lagMember 21) = true := by decide +kernel
theorem symmetricRow22 : (List.range 41).all (fun j => atEntry 22 j == atEntry j 22) = true := by decide +kernel
theorem laguerreRow22 : (List.range 23).all (lagMember 22) = true := by decide +kernel
theorem symmetricRow23 : (List.range 41).all (fun j => atEntry 23 j == atEntry j 23) = true := by decide +kernel
theorem laguerreRow23 : (List.range 24).all (lagMember 23) = true := by decide +kernel
theorem symmetricRow24 : (List.range 41).all (fun j => atEntry 24 j == atEntry j 24) = true := by decide +kernel
theorem laguerreRow24 : (List.range 25).all (lagMember 24) = true := by decide +kernel
theorem symmetricRow25 : (List.range 41).all (fun j => atEntry 25 j == atEntry j 25) = true := by decide +kernel
theorem laguerreRow25 : (List.range 26).all (lagMember 25) = true := by decide +kernel
theorem symmetricRow26 : (List.range 41).all (fun j => atEntry 26 j == atEntry j 26) = true := by decide +kernel
theorem laguerreRow26 : (List.range 27).all (lagMember 26) = true := by decide +kernel
theorem symmetricRow27 : (List.range 41).all (fun j => atEntry 27 j == atEntry j 27) = true := by decide +kernel
theorem laguerreRow27 : (List.range 28).all (lagMember 27) = true := by decide +kernel
theorem symmetricRow28 : (List.range 41).all (fun j => atEntry 28 j == atEntry j 28) = true := by decide +kernel
theorem laguerreRow28 : (List.range 29).all (lagMember 28) = true := by decide +kernel
theorem symmetricRow29 : (List.range 41).all (fun j => atEntry 29 j == atEntry j 29) = true := by decide +kernel
theorem laguerreRow29 : (List.range 30).all (lagMember 29) = true := by decide +kernel
theorem symmetricRow30 : (List.range 41).all (fun j => atEntry 30 j == atEntry j 30) = true := by decide +kernel
theorem laguerreRow30 : (List.range 31).all (lagMember 30) = true := by decide +kernel
theorem symmetricRow31 : (List.range 41).all (fun j => atEntry 31 j == atEntry j 31) = true := by decide +kernel
theorem laguerreRow31 : (List.range 32).all (lagMember 31) = true := by decide +kernel
theorem symmetricRow32 : (List.range 41).all (fun j => atEntry 32 j == atEntry j 32) = true := by decide +kernel
theorem laguerreRow32 : (List.range 33).all (lagMember 32) = true := by decide +kernel
theorem symmetricRow33 : (List.range 41).all (fun j => atEntry 33 j == atEntry j 33) = true := by decide +kernel
theorem laguerreRow33 : (List.range 34).all (lagMember 33) = true := by decide +kernel
theorem symmetricRow34 : (List.range 41).all (fun j => atEntry 34 j == atEntry j 34) = true := by decide +kernel
theorem laguerreRow34 : (List.range 35).all (lagMember 34) = true := by decide +kernel
theorem symmetricRow35 : (List.range 41).all (fun j => atEntry 35 j == atEntry j 35) = true := by decide +kernel
theorem laguerreRow35 : (List.range 36).all (lagMember 35) = true := by decide +kernel
theorem symmetricRow36 : (List.range 41).all (fun j => atEntry 36 j == atEntry j 36) = true := by decide +kernel
theorem laguerreRow36 : (List.range 37).all (lagMember 36) = true := by decide +kernel
theorem symmetricRow37 : (List.range 41).all (fun j => atEntry 37 j == atEntry j 37) = true := by decide +kernel
theorem laguerreRow37 : (List.range 38).all (lagMember 37) = true := by decide +kernel
theorem symmetricRow38 : (List.range 41).all (fun j => atEntry 38 j == atEntry j 38) = true := by decide +kernel
theorem laguerreRow38 : (List.range 39).all (lagMember 38) = true := by decide +kernel
theorem symmetricRow39 : (List.range 41).all (fun j => atEntry 39 j == atEntry j 39) = true := by decide +kernel
theorem laguerreRow39 : (List.range 40).all (lagMember 39) = true := by decide +kernel
theorem symmetricRow40 : (List.range 41).all (fun j => atEntry 40 j == atEntry j 40) = true := by decide +kernel
theorem laguerreRow40 : (List.range 41).all (lagMember 40) = true := by decide +kernel

end W10CGL
