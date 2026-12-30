import Dec30QCFluxThreshold

/-! Numerical bounds on the five fixed connection polynomials. -/
namespace ThreeCubesResearch.QC

namespace Flux
open Polynomial
noncomputable section

variable {l m a r x H J : ℚ} {P Q : Poly} {d i j L : ℕ}


open ICN.Thue (S O)
variable {u v w : S} {n N K : ℚ}

variable {z y c k p q t : ℚ} {T b h : ℕ}

set_option maxHeartbeats 800000 in
theorem cap_D (hn : 24 ≤ H) (hl : |l| ≤ H) (hm : |m| ≤ H) :
    mass 1 (D l m) ≤ H^200 := by
  have L := Cap.C hl
  have M := Cap.C hm
  have Z := Cap.X H
  have O := Cap.one H
  have e :=
    (Cap.add hn (Cap.sub hn (Cap.add hn (Cap.add hn (Cap.add hn (Cap.add hn (Cap.mul (Cap.pow
      (Cap.add hn (Cap.mul (Cap.num hn 3 (by decide)) (Cap.pow M 2)) O) 2) (Cap.pow Z 6)) (Cap.mul
      (Cap.mul (Cap.mul (Cap.mul (Cap.num hn 24 (by decide)) L) M) (Cap.add hn (Cap.mul (Cap.num hn
      3 (by decide)) (Cap.pow M 2)) O)) (Cap.pow Z 5))) (Cap.mul (Cap.mul (Cap.mul (Cap.num hn 24
      (by decide)) (Cap.pow L 2)) (Cap.add hn (Cap.mul (Cap.num hn 9 (by decide)) (Cap.pow M 2)) O))
      (Cap.pow Z 4))) (Cap.mul (Cap.mul (Cap.mul (Cap.num hn 8 (by decide)) M) (Cap.sub hn (Cap.sub
      hn (Cap.mul (Cap.num hn 36 (by decide)) (Cap.pow L 3)) (Cap.pow M 2)) (Cap.num hn 3 (by decide)))) (Cap.pow Z 3))) (Cap.mul (Cap.mul (Cap.mul (Cap.num hn 48 (by decide)) L) (Cap.sub
      hn (Cap.sub hn (Cap.mul (Cap.num hn 3 (by decide)) (Cap.pow L 3)) (Cap.pow M 2)) O)) (Cap.pow
      Z 2))) (Cap.mul (Cap.mul (Cap.mul (Cap.num hn 96 (by decide)) (Cap.pow L 2)) M) Z)) (Cap.mul
      (Cap.num hn 16 (by decide)) (Cap.sub hn O (Cap.mul (Cap.num hn 4 (by decide)) (Cap.pow L
      3)))))
  exact e.mono (by linarith) (by decide : _ ≤ 200)

set_option maxHeartbeats 800000 in
theorem cap_U (hn : 24 ≤ H) (hl : |l| ≤ H) (hm : |m| ≤ H) :
    mass 1 (U l m) ≤ H^200 := by
  have L := Cap.C hl
  have M := Cap.C hm
  have Z := Cap.X H
  have O := Cap.one H
  have e :=
    (Cap.mul (Cap.mul (Cap.num hn 4 (by decide)) (Cap.pow Z 2)) (Cap.sub hn (Cap.add hn (Cap.add hn
      (Cap.add hn (Cap.mul (Cap.mul (Cap.add hn (Cap.mul (Cap.num hn 3 (by decide)) (Cap.pow M 2))
      O) M) (Cap.pow Z 3)) (Cap.mul (Cap.mul (Cap.mul (Cap.num hn 4 (by decide)) L) (Cap.add hn
      (Cap.mul (Cap.num hn 4 (by decide)) (Cap.pow M 2)) O)) (Cap.pow Z 2))) (Cap.mul (Cap.mul
      (Cap.mul (Cap.num hn 28 (by decide)) (Cap.pow L 2)) M) Z)) (Cap.mul (Cap.num hn 16 (by decide)) (Cap.pow L 3))) (Cap.num hn 4 (by decide))))
  exact e.mono (by linarith) (by decide : _ ≤ 200)

set_option maxHeartbeats 800000 in
theorem cap_V (hn : 24 ≤ H) (hl : |l| ≤ H) (hm : |m| ≤ H) :
    mass 1 (V l m) ≤ H^200 := by
  have L := Cap.C hl
  have M := Cap.C hm
  have Z := Cap.X H
  have O := Cap.one H
  have e :=
    (Cap.add hn (Cap.add hn (Cap.add hn (Cap.add hn (Cap.add hn (Cap.mul (Cap.pow (Cap.add hn
      (Cap.mul (Cap.num hn 3 (by decide)) (Cap.pow M 2)) O) 2) (Cap.pow Z 5)) (Cap.mul (Cap.mul
      (Cap.mul (Cap.mul (Cap.num hn 20 (by decide)) L) M) (Cap.add hn (Cap.mul (Cap.num hn 3 (by decide)) (Cap.pow M 2)) O)) (Cap.pow Z 4))) (Cap.mul (Cap.mul (Cap.mul (Cap.num hn 160 (by decide)) (Cap.pow L 2)) (Cap.pow M 2)) (Cap.pow Z 3))) (Cap.mul (Cap.mul (Cap.mul (Cap.num hn
      4 (by decide)) M) (Cap.sub hn (Cap.add hn (Cap.mul (Cap.num hn 52 (by decide)) (Cap.pow L 3))
      (Cap.mul (Cap.num hn 3 (by decide)) (Cap.pow M 2))) (Cap.num hn 7 (by decide)))) (Cap.pow Z
      2))) (Cap.mul (Cap.mul (Cap.mul (Cap.num hn 16 (by decide)) L) (Cap.sub hn (Cap.add hn
      (Cap.mul (Cap.num hn 7 (by decide)) (Cap.pow L 3)) (Cap.mul (Cap.num hn 3 (by decide))
      (Cap.pow M 2))) O)) Z)) (Cap.mul (Cap.mul (Cap.num hn 48 (by decide)) (Cap.pow L 2)) M))
  exact e.mono (by linarith) (by decide : _ ≤ 200)

set_option maxHeartbeats 800000 in
theorem cap_W (hn : 24 ≤ H) (hl : |l| ≤ H) (hm : |m| ≤ H) :
    mass 1 (W l m) ≤ H^200 := by
  have L := Cap.C hl
  have M := Cap.C hm
  have Z := Cap.X H
  have O := Cap.one H
  have e :=
    (Cap.mul (Cap.mul (Cap.mul (Cap.num hn 2 (by decide)) (Cap.sub hn (Cap.add hn (Cap.mul (Cap.num
      hn 2 (by decide)) L) (Cap.mul M Z)) Z)) (Cap.add hn (Cap.add hn (Cap.mul (Cap.num hn 2 (by decide)) L) (Cap.mul M Z)) Z)) (Cap.sub hn (Cap.add hn (Cap.mul (Cap.num hn 3 (by decide))
      (Cap.pow M 2)) O) (Cap.mul (Cap.num hn 4 (by decide)) (Cap.pow L 3))))
  exact e.mono (by linarith) (by decide : _ ≤ 200)

set_option maxHeartbeats 800000 in
theorem cap_B (hn : 24 ≤ H) (hl : |l| ≤ H) (hm : |m| ≤ H) :
    mass 1 (B l m) ≤ H^200 := by
  have L := Cap.C hl
  have M := Cap.C hm
  have Z := Cap.X H
  have O := Cap.one H
  have e :=
    (Cap.mul (Cap.mul (Cap.num hn 2 (by decide)) Z) (Cap.add hn (Cap.add hn (Cap.add hn (Cap.add hn
      (Cap.mul (Cap.pow (Cap.add hn (Cap.mul (Cap.num hn 3 (by decide)) (Cap.pow M 2)) O) 2)
      (Cap.pow Z 4)) (Cap.mul (Cap.mul (Cap.mul (Cap.mul (Cap.num hn 20 (by decide)) L) M) (Cap.add
      hn (Cap.mul (Cap.num hn 3 (by decide)) (Cap.pow M 2)) O)) (Cap.pow Z 3))) (Cap.mul (Cap.mul
      (Cap.mul (Cap.num hn 4 (by decide)) (Cap.pow L 2)) (Cap.add hn (Cap.mul (Cap.num hn 37 (by decide)) (Cap.pow M 2)) (Cap.num hn 3 (by decide)))) (Cap.pow Z 2))) (Cap.mul (Cap.mul
      (Cap.mul (Cap.num hn 16 (by decide)) M) (Cap.sub hn (Cap.mul (Cap.num hn 10 (by decide))
      (Cap.pow L 3)) O)) Z)) (Cap.mul (Cap.mul (Cap.num hn 16 (by decide)) L) (Cap.sub hn (Cap.mul
      (Cap.num hn 4 (by decide)) (Cap.pow L 3)) O))))
  exact e.mono (by linarith) (by decide : _ ≤ 200)


#print axioms cap_D
#print axioms cap_U
#print axioms cap_V
#print axioms cap_W
#print axioms cap_B


end
end Flux

end ThreeCubesResearch.QC
