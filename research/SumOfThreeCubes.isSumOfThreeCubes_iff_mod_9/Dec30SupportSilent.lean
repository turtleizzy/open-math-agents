import Dec30SupportActive
import Dec30AxesReduce

/-! Tangency couples the three weighted coordinate discrepancies. -/
namespace ThreeCubesResearch.Support

open Stride Seven FX.Mesh RootBarrier Block Switch Ladder Axes
variable {n D : ℤ} {p ℓ E B g b : ℕ} {A W : Vec} {T : ℕ → Vec}

variable {i : Fin 3}

def Silent (D : ℤ) (A : Vec) (T : ℕ → Vec) (p : ℕ) (i : Fin 3) :=
  ∀ h : ℕ, (↑(p^h:ℕ):ℤ)∣(A i-D*T (p^h) i)*A i^2

theorem actual (f : Fixed n D A E T) (hp : p.Prime)
    (k : Silent D A T p i) (u : A i≠0) : Agrees D A T p i := by
  let j := (A i^2).natAbs
  have v : j< p^j := Nat.lt_pow_self hp.one_lt
  have w : |A i^2|≤(↑(p^j:ℕ):ℤ) := by
    rw [←Int.natCast_natAbs]
    exact_mod_cast v.le
  intro h
  have a := k (j+h)
  rw [pow_add,mul_comm _ (A i^2)] at a
  have b := cancel_prime hp rfl rfl (pow_ne_zero 2 u) w a
  by_contra g
  exact differs_above f hp (Nat.mul_pos (pow_pos hp.pos _) (pow_pos hp.pos _))
    (dvd_mul_left _ _) g b

theorem audible (k : ¬Silent D A T p i) : A i≠0 ∧ ¬Agrees D A T p i := by
  constructor
  · intro r;apply k;intro h;simp [r]
  · intro r;exact k (fun h => dvd_mul_of_dvd_left (r h) _)

theorem silent_of_two (f : Fixed n D A E T) (hp : p.Prime) (l : Frozen b D A T)
    (k : Silent D A T p 1) (r : Silent D A T p 2) : Silent D A T p 0 := by
  intro h
  have t := pow_pos hp.pos h
  have v := tangent_mod f l t t (dvd_refl _)
  simp only [polar,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at v
  exact (dvd_add_left (k h)).mp ((dvd_add_left (r h)).mp v)

theorem silent_turn (i : Fin 3) (f : Fixed n D A E T) (hp : p.Prime)
    (s : Slow g b T) (rate : 5*g<2*b)
    (k : Silent D A T p (i+1)) (r : Silent D A T p (i+2)) : Silent D A T p i := by
  have t := f.turn i 1 Nat.one_pos
  have u : Slow g b (fun q => turn i (T q)) := by
    obtain ⟨C,N,a⟩ := s
    exact ⟨C,N,fun q e => (pow_le_pow_left₀ (sz_nonneg _) (turn_le _ _) b).trans (a q e)⟩
  have d := silent_of_two t hp (freeze t u rate) k r
  simpa only [Silent,turn,add_zero] using d

#print axioms actual
#print axioms silent_turn

end ThreeCubesResearch.Support
