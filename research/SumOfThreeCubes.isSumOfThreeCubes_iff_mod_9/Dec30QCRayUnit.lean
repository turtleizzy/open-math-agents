import Dec30QCRayPrimitive

/-! At a split prime a primitive linear denominator excludes at most one of the local embeddings. -/
namespace ThreeCubesResearch.QC

namespace Kit
open Stride FX.Mesh

variable {n c t : ℤ} {p : ℕ} {b : Branch n c}

def Branch.places (b : Branch n c) : Set ℕ :=
  {p : ℕ | ∃ t, Ready p c 0 t ∧ (b.W t:ZMod p) ≠ 0}

theorem Branch.safe_place (hp : p.Prime) (h : p ∈ b.safe) : p ∈ b.places := by
  obtain ⟨⟨t,ht⟩,cp⟩ := h
  have d : (p:ℤ) ∣ t^3-c :=
    dvd_trans (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _) ht.2
  exact ⟨t,ht,cast_unit.mpr ((prime_cop hp).mp (b.unit cp d))⟩

theorem Branch.primitive.only_one (e : b.primitive) (hp : p.Prime)
    {t u : ℤ} (h : (b.W t:ZMod p)=0) (g : (b.W u:ZMod p)=0) :
    (t:ZMod p)=u := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,d,z⟩ := e
  let V := b.D*b.E
  let D := b.U*b.C
  change a*V+d*D=1 at z
  change ((V-D*t:ℤ):ZMod p)=0 at h
  change ((V-D*u:ℤ):ZMod p)=0 at g
  push_cast at h g
  have nz : (D:ZMod p) ≠ 0 := by
    intro k
    rw [k,zero_mul,sub_zero] at h
    have l := congrArg (Int.cast : ℤ → ZMod p) z
    simp [h,k] at l
  apply mul_left_cancel₀ nz
  linear_combination g-h

theorem split_unity (hp : p.Prime) (sp : p%3=1) :
    ∃ w : ZMod p, w^3=1 ∧ w≠1 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨w,e⟩ := third_root (p:=p) (m:=(p-1)/3) (by omega) (by have := hp.one_lt;omega)
  refine ⟨w,by linear_combination (w-1)*e,?_⟩
  intro f
  rw [f] at e
  have g : (3:ZMod p)=0 := by linear_combination e
  have h := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using g)
  exact (show p≠3 by omega) ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h)

theorem Branch.primitive.split (e : b.primitive) (hp : p.Prime) (sp : p%3=1)
    (h : Local c p) : p ∈ b.places := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨t,ht⟩ := h
  by_cases g : (b.W t:ZMod p)=0
  · obtain ⟨w,hw,nw⟩ := split_unity hp sp
    let u : ℤ := ((t:ZMod p)*w).val
    have k : (u:ZMod p)=(t:ZMod p)*w := by simp [u]
    have d : (p:ℤ) ∣ t^3-c :=
      dvd_trans (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _) ht.2
    have r : Ready p c 0 u := by
      have z : w ≠ 0 := by intro v;rw [v,zero_pow (by decide)] at hw;exact zero_ne_one hw
      refine ⟨by rw [k];exact mul_ne_zero ht.1 z,?_⟩
      simp only [ram,if_neg (by omega : p≠3),one_mul,zero_add,pow_one]
      rw [←ZMod.intCast_zmod_eq_zero_iff_dvd] at d ⊢
      push_cast at d ⊢
      rw [k,mul_pow,hw,mul_one]
      exact d
    refine ⟨u,r,fun f => nw ?_⟩
    apply mul_left_cancel₀ ht.1
    rw [mul_one,←k]
    exact e.only_one hp f g
  exact ⟨t,ht,g⟩

#print axioms Branch.primitive.split

end Kit

end ThreeCubesResearch.QC
