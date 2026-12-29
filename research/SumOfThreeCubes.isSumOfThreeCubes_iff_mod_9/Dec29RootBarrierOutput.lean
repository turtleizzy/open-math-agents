import Dec29RootBarrierData

/-! Combining the two projected congruences with the remaining scalar approximation. -/
namespace ThreeCubesResearch.RootBarrier

open Stride FX.Mesh Seven Block

variable {n D t G m j k : ℤ} {A : Vec} {T : ℕ → Vec} {E B H K L g S u : ℕ}

structure Packet (A X : Vec) (B H K L : ℕ) (t m j : ℤ) : Prop where
  nz : t≠0
  size : |t|≤((H:ℤ)*K)^2
  one : (B:ℤ)∣m-t*slope A X 1
  two : (B:ℤ)∣j-t*slope A X 2
  left : |m|≤ L
  right : |j|≤ L

theorem packet (s : Scales D A E B H K L) (X : Vec) :
    ∃ t m j, Packet A X B H K L t m j := by
  obtain ⟨t,m,j,o,p,a,b,d,e⟩ := grid
    (by have := s.hp;have := s.kp;positivity)
    (by have := s.lp;positivity) s.cast (slope A X 1) (slope A X 2)
  exact ⟨t,m,j,o,p,d,e,a,b⟩

theorem output (s : Scales D A E B H K L) (f : Fixed n D A E T) (hu : 0< u) (du : B∣u)
    (onPlane : polar (A-D • T u) A=0)
    (d : Packet A (T u) B H K L t m j)
    (v : (B:ℤ)∣k-G*(t*(T u 0)^2)) (pos : 0< G)
    (l : G≤(2*(E:ℤ)+1)*K) (all : (g:ℤ)∣G) (co : ∃ r : ℕ, g=1+E*r)
    (p : 0< S) (large : (S:ℤ)*G*L≤(2*(E:ℤ)+1)*B) (short : (S:ℤ)*|k|≤3*B) :
    test D A E T B g S := by
  have ps := s.bp
  have pg : 0< g := by obtain ⟨r,rfl⟩ := co;omega
  have c : IsCoprime (g:ℤ) B := by obtain ⟨r,rfl⟩ := co;exact s.cop _
  have r := right_mod d.one d.two v
  have eq := f.common ps (by positivity : 0< g*B) hu (dvd_mul_left _ _) du
  refine ⟨lift A G m j k,f.parallel ps pg co c (left_mod all A m j k) r eq,
    transfer_nonzero r ?_ eq,lift_size pos (by exact_mod_cast p) d.left d.right large short A⟩
  have a := s.at_lift f hu du onPlane
  have b := (mul_le_mul_of_nonneg_right d.size (abs_nonneg (coeff A 0))).trans_lt s.first
  apply a.moving d.nz b d.one d.two pos d.left d.right
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right l (abs_nonneg _))
    (by positivity)).trans_lt s.second

#print axioms packet
#print axioms output

end ThreeCubesResearch.RootBarrier
