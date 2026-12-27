import Dec27TurnParity

/-! Even a nonprimitive order element yields the primary factorization.
When a prime divides both norm coordinates, the matching congruence
allows a whole cube to be removed. -/
namespace ThreeCubesResearch.ReciprocalPlane.Turn
open Compression

variable {p g D E A f q : ℤ}

def Factored (f T q : ℤ) := ∃ u v : ℤ, q=u^2-u*v+v^2 ∧ 2*f+T=3*u*v*(u-v) ∧
  T=(u+v)*(u-2*v)*(2*u-v)

theorem Factored.scale {T : ℤ} (h : Factored f T q) (p : ℤ) :
    Factored (p^3*f) (p^3*T) (p^2*q) := by
  obtain ⟨u,v,h1,h2,h3⟩ := h
  refine ⟨p*u,p*v,?_,?_,?_⟩
  · linear_combination p^2*h1
  · linear_combination p^3*h2
  · linear_combination p^3*h3

theorem Factored.even {T : ℤ} (h : Factored f T q) : 2∣T := by
  obtain ⟨u,v,_,_,e⟩ := h
  rw [e]
  have h2 : ∀ x y : ZMod 2, (x+y)*(x-2*y)*(2*x-y)=0 := by decide
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
  push_cast
  exact h2 _ _

theorem extract (hp : Prime p) (h3 : ¬p∣3) (hf : p∣f) (hq : p∣q)
    (he : J f (f+p^3*D)=q^3) : p^3∣f ∧ p^2∣q := by
  obtain ⟨a,rfl⟩ := hf
  obtain ⟨b,rfl⟩ := hq
  unfold J at he
  have h1 : 3*a^2=p*(b^3-3*p*a*D-p^3*D^2) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hp.ne_zero)
    linear_combination he
  obtain ⟨c,rfl⟩ := hp.dvd_of_dvd_pow (n:=2)
    ((hp.dvd_or_dvd (show p∣3*a^2 from ⟨_,h1⟩)).resolve_left h3)
  have h2 : b^3=p*(3*c^2+3*p*c*D+p^2*D^2) := by
    apply mul_left_cancel₀ hp.ne_zero
    linear_combination -h1
  obtain ⟨d,rfl⟩ := hp.dvd_of_dvd_pow (n:=3) (show p∣b^3 from ⟨_,h2⟩)
  have h4 : 3*c^2=p*(p*d^3-3*c*D-p*D^2) := by
    apply mul_left_cancel₀ hp.ne_zero
    linear_combination -h2
  obtain ⟨e,rfl⟩ := hp.dvd_of_dvd_pow (n:=2)
    ((hp.dvd_or_dvd (show p∣3*c^2 from ⟨_,h4⟩)).resolve_left h3)
  exact ⟨⟨e,by ring⟩,⟨d,by ring⟩⟩

private theorem obstruction_table : ∀ a b : ZMod 9, (a^3*b)^2=4 →
    b^2=4 ∧ a≠3 := by decide

theorem extract_residue {l : ℕ} (hl : l.Prime)
    (h : ((((l:ℤ)^3*D:ℤ):ZMod 9))^2=4) :
    (D:ZMod 9)^2=4 ∧ ¬(l:ℤ)∣3 := by
  rw [Int.cast_mul,Int.cast_pow] at h
  obtain ⟨hd,hn⟩ := obstruction_table _ _ h
  refine ⟨hd,?_⟩
  intro he
  have h3 : l∣3 := by exact_mod_cast he
  have e := (Nat.prime_dvd_prime_iff_eq hl (by decide)).mp h3
  subst l
  exact hn (by norm_num)

#print axioms extract
#print axioms extract_residue
end ThreeCubesResearch.ReciprocalPlane.Turn
