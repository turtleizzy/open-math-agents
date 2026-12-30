import Dec30PellGridSeed

/-! A nonzero cubic residue lifts to all powers away from three, and the finite conditions are open. -/
namespace ThreeCubesResearch.PellGrid

open NX.Toric

set_option maxHeartbeats 1600000

variable {n : ℤ} {P : Test}

def Cube (p : ℕ) (x : ℤ) : Prop :=
  ∃ y : ZMod p, y≠0 ∧ (x:ZMod p)=y^3

def Check (p : ℕ) (t : ℤ) : Test :=
  fun a b c _ => Cube p (t*a) ∧ Cube p (t*b) ∧ Cube p (t*c)

variable {p : ℕ} {x y t : ℤ}

theorem Cube.congr (h : Cube p x) (e : (y:ZMod p)=x) : Cube p y := by
  obtain ⟨r,hr,i⟩ := h
  exact ⟨r,hr,e.trans i⟩

theorem Cube.lift (h : Cube p x) (hp : p.Prime) (c : IsCoprime 3 (p:ℤ)) :
    Local (p:ℤ) x := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨r,hr,i⟩ := h
  let u : ℤ := (r⁻¹).val
  have hu : (u:ZMod p)=r⁻¹ := by simp [u]
  have w : (p:ℤ) ∣ u^3*x-1 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    push_cast
    rw [hu,i,← mul_pow,inv_mul_cancel₀ hr]
    simp
  have z : IsCoprime u (p:ℤ) := by
    obtain ⟨v,hv⟩ := w
    exact ⟨u^2*x,-v,by linear_combination hv⟩
  exact (away w c).unscale z

theorem Check.congr {a b c d A B C D : ℤ} (h : Check p t a b c d)
    (i : (A:ZMod p)=a) (j : (B:ZMod p)=b) (k : (C:ZMod p)=c) : Check p t A B C D :=
  ⟨h.1.congr (by simp [i]),h.2.1.congr (by simp [j]),h.2.2.congr (by simp [k])⟩

theorem Check.stable (t : ℤ) (hp : p.Prime) : Stable (Check p t) := by
  constructor
  · exact fun h => ⟨h.2.1,h.1,h.2.2⟩
  · exact fun h => ⟨h.2.2,h.2.1,h.1⟩
  intro a b c d h
  refine ⟨p,by exact_mod_cast hp.ne_zero,?_⟩
  intro A B C D i j k _
  have e {x y : ℤ} (l : (p:ℤ) ∣ x-y) : (x:ZMod p)=y := by
    simpa [sub_eq_zero] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr l
  exact h.congr (e i) (e j) (e k)

#print axioms Cube.lift
#print axioms Check.stable

end ThreeCubesResearch.PellGrid
