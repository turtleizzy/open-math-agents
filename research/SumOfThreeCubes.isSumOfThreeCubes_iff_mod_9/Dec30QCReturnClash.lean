import Dec30QCReturnDistinct

/-! The projected tangent line would be too small for the local agreement forced by the long first stretch. -/
namespace ThreeCubesResearch.QC

namespace Return
noncomputable section
open Stride FX.Mesh DyadicCount
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

theorem descaling (hp : p.Prime) (d : ∀ j, (p:ℤ)^b ∣ v j) (g : Box p (b+k) v) :
    ∃ R : Vec, v=(p:ℤ)^b • R ∧ Box p k R := by
  choose R e using d
  have pp := hp.pos
  refine ⟨R,funext e,fun i => ⟨hp,?_⟩⟩
  have y := (g i).le
  rw [e,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (p:ℤ)^b),pow_add] at y
  exact le_of_mul_le_mul_left y (by positivity)

theorem clash (nc : ∀ z : ℤ, z^3 ≠ n) (pa : 0 < a) (deep : 1000000*a ≤ b)
    (s : Slope n t p b (4*a) W U) (k : ¬ Track p (b+1) W V)
    (near : Near p b V U) (e : Touch n t p b W v V P E) (d : ∀ j, (p:ℤ)^b ∣ v j)
    (wv : dot W v=0) (nz : v ≠ 0) (g : Box p (b+(b+a+3)) v) : False := by
  have hp := s.hn.prime
  have pp := hp.pos
  have p1 : (1:ℤ) < p := by exact_mod_cast hp.one_lt
  have y : (p:ℤ)^b ≠ 0 := by positivity
  obtain ⟨R,h,r⟩ := descaling hp d g
  obtain ⟨A,D,C,B⟩ := s.recover (by omega) (by omega : 60*(4*a)+(b-240*a) ≤ b) (by omega)
  have nR : R ≠ 0 := fun f => nz (by rw [h,f,smul_zero])
  have rw0 : polar R A=0 := by
    apply C.normal
    rw [h,MeshContact.dot_scale] at wv
    exact (mul_eq_zero.mp wv).resolve_left y
  have rw1 : polar R P=0 := by
    apply (mul_eq_zero.mp (show (p:ℤ)^b*polar R P=0 from ?_)).resolve_left y
    have u := e.tangent
    rw [h,show polar ((p:ℤ)^b • R) P=(p:ℤ)^b*polar R P by simp [polar];ring] at u
    exact u
  have bd : 1000 ≤ (p:ℤ)^(250*a) := by
    have z : (1000:ℤ) ≤ (2:ℤ)^10 := by decide
    exact (z.trans (pow_le_pow_left₀ (by decide) (by exact_mod_cast hp.two_le) 10)).trans
      (pow_le_pow_right₀ p1.le (by omega))
  have wa := B.near.trans ((near.down (by omega : b-240*a ≤ b)).scale D).symm
  have we := e.close.down (by omega : b-240*a ≤ b+1)
  have gap := separation nc bd (B.fa.mono (by omega)).size C.nz C.dn e.en C.level e.level
    (e.tangent_plane C) nR rw0 rw1 (e.distinct hp C k) (e.cop hp (b-240*a)) (wa.chord we)
  apply gap.not_gt
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right r.size (by positivity))
  rw [← pow_mul,← pow_add,← pow_mul]
  exact pow_lt_pow_right₀ p1 (by omega)

#print axioms clash

end
end Return

end ThreeCubesResearch.QC
