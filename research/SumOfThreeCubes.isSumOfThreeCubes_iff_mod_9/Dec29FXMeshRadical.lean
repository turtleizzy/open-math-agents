import Dec29FXMeshRemove

/-! From squared coordinates at a set of primes to one rational triple.
All identities use the integer lattice and arbitrary residue rings. -/
namespace ThreeCubesResearch.MeshSharp
open Stride XS MeshContact

section Radical

variable {R : Type*} [CommRing R]

def polarSum (n d a b c : R) := n^2 * d^3 - a^3 - b^3 - c^3

def splitFactor (n d a b c : R) := 2 * a^3 + polarSum n d a b c

def splitValue (n d a b c : R) :=
  8*n^2*d^3*a^3 + (polarSum n d a b c)^2 - 4*(a^3*b^3+b^3*c^3+c^3*a^3)

theorem radical_eq {n d a b c x y z : R}
    (f : x^3+y^3+z^3=n) (h : a=d*x^2) (i : b=d*y^2) (j : c=d*z^2) :
    4*n*d^2*a*splitFactor n d a b c*x = splitValue n d a b c := by
  subst n a b c
  unfold splitValue splitFactor polarSum
  ring

theorem factor_eq {n d a b c x y z : R}
    (f : x^3+y^3+z^3=n) (h : a=d*x^2) (i : b=d*y^2) (j : c=d*z^2) :
    2*(n^2*d^3-b^3)*(n^2*d^3-c^3) =
      d^3*splitFactor n d a b c*(n+y^3)*(n+z^3) := by
  subst n a b c
  unfold splitFactor polarSum
  ring

end Radical

variable {T : ℕ → Vec} {S : Finset ℕ} {A X : Vec} {M p k : ℕ}
  {n D C a b c x y z : ℤ}

theorem modular_radical (m : ℕ) (f : (m:ℤ) ∣ x^3+y^3+z^3-n)
    (h : (m:ℤ) ∣ a-D*x^2) (i : (m:ℤ) ∣ b-D*y^2) (j : (m:ℤ) ∣ c-D*z^2) :
    (m:ℤ) ∣ splitValue n D a b c - 4*n*D^2*a*splitFactor n D a b c*x ∧
    (m:ℤ) ∣ 2*(n^2*D^3-b^3)*(n^2*D^3-c^3) -
      D^3*splitFactor n D a b c*(n+y^3)*(n+z^3) := by
  simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd] at f h i j ⊢
  unfold splitValue splitFactor polarSum
  push_cast at f h i j ⊢
  have r := radical_eq (sub_eq_zero.mp f) (sub_eq_zero.mp h)
    (sub_eq_zero.mp i) (sub_eq_zero.mp j)
  have t := factor_eq (sub_eq_zero.mp f) (sub_eq_zero.mp h)
    (sub_eq_zero.mp i) (sub_eq_zero.mp j)
  exact ⟨sub_eq_zero.mpr r.symm, sub_eq_zero.mpr t⟩

theorem cube_rot (V : Vec) (i : Fin 3) :
    cube V = V i^3 + V (i+1)^3 + V (i+2)^3 := by
  fin_cases i
  · rfl
  · change _ = V 1^3 + V 2^3 + V 0^3
    unfold cube; ring
  · change _ = V 2^3 + V 0^3 + V 1^3
    unfold cube; ring

theorem forbidden (hn : ¬Represented n) (nd : D ≠ 0) (a : ℤ) :
    n^2*D^3-a^3 ≠ 0 := by
  intro e
  have nz := nz_of_absent hn
  have an : a ≠ 0 := by
    intro eq
    apply mul_ne_zero (pow_ne_zero 2 nz) (pow_ne_zero 3 nd)
    simpa [eq] using e
  have h : a^3*n = (n*D)^3 := by linear_combination -n*e
  have d : a^3 ∣ (n*D)^3 := ⟨n,h.symm⟩
  obtain ⟨u,hu⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff (by decide : (3:ℕ)≠0)).mp d
  rw [hu,mul_pow] at h
  exact hn ⟨u,0,0,by simpa using (mul_left_cancel₀ (pow_ne_zero 3 an) h).symm⟩

def SquaresAt (T : ℕ → Vec) (p : ℕ) (D : ℤ) (A : Vec) :=
  AtPrime (fun q => Square (T q)) p D A

theorem SquaresAt.identities (s : SquaresAt T p D A)
    (f : Family n C T) (hp : p.Prime) (i : Fin 3) (j : ℕ) :
    (p:ℤ)^j ∣ splitValue n D (A i) (A (i+1)) (A (i+2)) -
      4*n*D^2*A i*splitFactor n D (A i) (A (i+1)) (A (i+2))*T (p^j) i ∧
    (p:ℤ)^j ∣ 2*(n^2*D^3-A (i+1)^3)*(n^2*D^3-A (i+2)^3) -
      D^3*splitFactor n D (A i) (A (i+1)) (A (i+2))*
        (n+T (p^j) (i+1)^3)*(n+T (p^j) (i+2)^3) := by
  have t := (dvd_pow_self _ (by decide : (2 : ℕ) ≠ 0)).trans
    (f.value (p^j) (pow_pos hp.pos _))
  rw [cube_rot _ i] at t
  rw [← Nat.cast_pow]
  apply modular_radical (p^j) t
  all_goals rw [Nat.cast_pow]
  · exact s j i
  · exact s j (i+1)
  · exact s j (i+2)

theorem SquaresAt.not_zero (s : SquaresAt T p D A) (f : Family n C T)
    (hp : p.Prime) (hn : ¬Represented n) (nd : D ≠ 0) (i : Fin 3) :
    splitFactor n D (A i) (A (i+1)) (A (i+2)) ≠ 0 := by
  intro e
  apply mul_ne_zero (mul_ne_zero (by decide : (2:ℤ)≠0) (forbidden hn nd (A (i+1))))
    (forbidden hn nd (A (i+2)))
  apply zero_of_all_powers hp
  intro j
  have h := (s.identities f hp i j).2
  simpa [e] using h

theorem SquaresAt.empty_coord (s : SquaresAt T p D A) (f : Family n C T)
    (hp : p.Prime) {i : Fin 3} (zero : A i = 0) (j : ℕ) :
    (p:ℤ)^j ∣ 0 - D*T (p^j) i := by
  have d : (p:ℤ)^(j*2) ∣ A i - D*T (p^(j*2)) i^2 := s _ i
  rw [zero,zero_sub,dvd_neg] at d
  have u : ((p:ℤ)^j)^2 ∣ (D*T (p^(j*2)) i)^2 := by
    rw [← pow_mul, mul_pow]
    convert dvd_mul_of_dvd_right d D using 1 <;> try rfl
    ring
  have t := (IsIntegrallyClosed.pow_dvd_pow_iff (by decide : (2:ℕ) ≠ 0)).mp u
  have h := f.compat _ _ (pow_pos hp.pos j) (pow_pos hp.pos (j*2))
    (pow_dvd_pow p (by omega)) i
  rw [Nat.cast_pow] at h
  rw [zero_sub,dvd_neg]
  convert dvd_sub t (dvd_mul_of_dvd_right h D) using 1
  ring

theorem anchor_coord (f : Family n C T) (ps : PrimeSet S n M)
    (many : 8 ≤ S.card) (hn : ¬Represented n) (nd : D ≠ 0)
    (s : ∀ p ∈ S, SquaresAt T p D A) (i : Fin 3) :
    ∃ d a : ℤ, d ≠ 0 ∧ ∀ p ∈ S, ∀ j : ℕ, (p:ℤ)^j ∣ a - d*T (p^j) i := by
  by_cases e : A i = 0
  · exact ⟨D,0,nd,fun p sp => (s p sp).empty_coord f (ps p sp).1 e⟩
  obtain ⟨p,sp⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  have u := (s p sp).not_zero f (ps p sp).1 hn nd i
  refine ⟨4*n*D^2*A i*splitFactor n D (A i) (A (i+1)) (A (i+2)),
      splitValue n D (A i) (A (i+1)) (A (i+2)),?_,?_⟩
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide)
      (nz_of_absent hn)) (pow_ne_zero 2 nd)) e) u
  · intro q sq j
    exact ((s q sq).identities f (ps q sq).1 i j).1

theorem square_recovery (f : Family n (factor n M) T)
    (ps : PrimeSet S n M) (many : 8 ≤ S.card) (nd : D ≠ 0)
    (s : ∀ p ∈ S, SquaresAt T p D A) : Represented n := by
  by_contra hn
  obtain ⟨d,a,dp,ha⟩ := anchor_coord f ps many hn nd s 0
  obtain ⟨e,b,ep,hb⟩ := anchor_coord f ps many hn nd s 1
  obtain ⟨g,c,gp,hc⟩ := anchor_coord f ps many hn nd s 2
  apply hn
  apply anchor_recovery (A := ![a*e*g,b*d*g,c*d*e]) f ps many
    (mul_ne_zero (mul_ne_zero dp ep) gp)
  intro p sp j i
  fin_cases i
  · change _ ∣ a*e*g-d*e*g*T (p^j) 0
    convert dvd_mul_of_dvd_right (ha p sp j) (e*g) using 1 <;> try rfl
    ring
  · change _ ∣ b*d*g-d*e*g*T (p^j) 1
    convert dvd_mul_of_dvd_right (hb p sp j) (d*g) using 1 <;> try rfl
    ring
  · change _ ∣ c*d*e-d*e*g*T (p^j) 2
    convert dvd_mul_of_dvd_right (hc p sp j) (d*e) using 1 <;> try rfl
    ring

#print axioms radical_eq
#print axioms factor_eq
#print axioms modular_radical
#print axioms anchor_coord
#print axioms square_recovery

end ThreeCubesResearch.MeshSharp
