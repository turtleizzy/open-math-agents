import Dec28SpinRow

/-! Joining primitive congruences and computing a determinant class whose common divisor divides two. -/
namespace ThreeCubesResearch.Spin
open Matrix Dec26GCMatrix NormGrid

variable {m n k x y z x' y' z' : ℤ}

theorem inverse_mod {a : ℤ} (h : IsCoprime m a) :
    ∃ b : ℤ, a*b ≡ 1 [ZMOD m] := by
  obtain ⟨i,j,e⟩ := h
  exact ⟨j,Int.modEq_iff_dvd.mpr ⟨i,by linear_combination -e⟩⟩

structure Clean (n m x y z : ℤ) : Prop where
  level : source x y z ≡ n [ZMOD m]
  unit : IsCoprime m (denominator x y z)
  two : ∃ b : ℤ, (x-y+z)*b ≡ 2 [ZMOD m]

theorem clean_of_unit (hs : source x y z ≡ n [ZMOD m])
    (hd : IsCoprime m (denominator x y z)) (he : IsCoprime m (x-y+z)) :
    Clean n m x y z := by
  obtain ⟨b,hb⟩ := inverse_mod he
  exact ⟨hs,hd,2*b,by rw [mul_left_comm];simpa using hb.mul_left 2⟩

theorem Clean.move (h : Clean n m x y z) (a : x' ≡ x [ZMOD m]) (b : y' ≡ y [ZMOD m])
    (c : z' ≡ z [ZMOD m]) : Clean n m x' y' z' := by
  obtain ⟨i,hi⟩ := h.two
  exact ⟨(source_congr a b c).trans h.level,coprime_transfer (den_congr a b c) h.unit,
    i,(((a.sub b).add c).mul_right i).trans hi⟩

theorem Clean.combine (ha : Clean n m x y z) (hb : Clean n k x y z) (hc : IsCoprime m k) :
    Clean n (m*k) x y z := by
  obtain ⟨i,hi⟩ := ha.two
  obtain ⟨j,hj⟩ := hb.two
  obtain ⟨t,ht,hu⟩ := NormLift.crt hc i j
  exact ⟨NormLift.combine hc ha.level hb.level,ha.unit.mul_left hb.unit,t,
    NormLift.combine hc ((ht.symm.mul_left _).trans hi) ((hu.symm.mul_left _).trans hj)⟩

theorem join_clean (ha : Clean n m x y z) (hb : Clean n k x' y' z') (hc : IsCoprime m k) :
    ∃ a b c : ℤ, Clean n (m*k) a b c := by
  obtain ⟨a,ha1,ha2⟩ := NormLift.crt hc x x'
  obtain ⟨b,hb1,hb2⟩ := NormLift.crt hc y y'
  obtain ⟨c,hc1,hc2⟩ := NormLift.crt hc z z'
  exact ⟨a,b,c,(ha.move ha1.symm hb1.symm hc1.symm).combine
    (hb.move ha2.symm hb2.symm hc2.symm) hc⟩

theorem join_row {d : ℤ} (ha : Row n m d x y z) (hb : Row n k d x' y' z') (hc : IsCoprime m k) :
    ∃ a b c : ℤ, Row n (m*k) d a b c := by
  obtain ⟨a,ha1,ha2⟩ := NormLift.crt hc x x'
  obtain ⟨b,hb1,hb2⟩ := NormLift.crt hc y y'
  obtain ⟨c,hc1,hc2⟩ := NormLift.crt hc z z'
  have u := ha.move ha1.symm hb1.symm hc1.symm
  have v := hb.move ha2.symm hb2.symm hc2.symm
  exact ⟨a,b,c,NormLift.combine hc u.level v.level,u.unit.mul_left v.unit,
    NormLift.combine hc u.mark v.mark⟩

theorem Clean.produce (ha : Clean n m x y z) :
    ∃ a b : ℤ, Row n m a x y z ∧ a*b ≡ 2 [ZMOD m] := by
  obtain ⟨t,ht⟩ := inverse_mod ha.unit
  obtain ⟨u,hu⟩ := ha.two
  have he : (x-y+z)*t*denominator x y z ≡ x-y+z [ZMOD m] := by
    rw [mul_assoc,_root_.mul_comm t]
    simpa using ht.mul_left (x-y+z)
  refine ⟨_,denominator x y z*u,⟨ha.level,ha.unit,he.symm⟩,?_⟩
  rw [← mul_assoc]
  exact (he.mul_right _).trans hu

end ThreeCubesResearch.Spin
