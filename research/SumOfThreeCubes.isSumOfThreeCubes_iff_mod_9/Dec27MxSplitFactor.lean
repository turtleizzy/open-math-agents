import Dec27MxStrict

/-! A primitive split factor at which n has a cube root.
The coefficients are those of (T+Dω)^3−n. -/
namespace ThreeCubesResearch.GUCone.Approx.Fixed

def realPart (n D T : ℤ) := T^3+D^3-3*T*D^2-n
def imagPart (D T : ℤ) := 3*T*D*(T-D)

def Splitting (n R : ℤ) : Prop :=
  (∃ z : ℤ, z^3≡n [ZMOD R]) ∧ ∀ p : ℕ, p.Prime → (p:ℤ)∣R → p%3=1

variable {n D T A B R p : ℤ}

theorem root_unity (hc : IsCoprime A B) (e : R=A^2-A*B+B^2) :
    ∃ t : ℤ, t^2+t+1 ≡ 0 [ZMOD R] ∧ A+B*t ≡ 0 [ZMOD R] := by
  have h : IsCoprime R B := by
    apply IsCoprime.symm
    apply coprime_mod (b:=A^2) _ hc.pow_left.symm
    exact Int.modEq_iff_dvd.mpr ⟨A-B,by linear_combination -e⟩
  obtain ⟨t,ht⟩ := solve_mul h (-A)
  have z : A+B*t ≡ 0 [ZMOD R] := (ht.add_left _).trans (from_eq (by ring))
  refine ⟨t,cancel (h.pow_right (n:=2)) ?_,z⟩
  have ez := ((ht.pow 2).add (ht.mul_right B)).add_right (B^2)
  refine (from_eq ?_).trans (ez.trans ?_)
  · ring
  refine Int.ModEq.trans (b:=R) (from_eq ?_) ?_
  · linear_combination -e
  rw [mul_zero]
  exact Int.modEq_zero_iff_dvd.mpr (dvd_refl _)

theorem split_factor (e : R=A^2-A*B+B^2) (ha : A=realPart n D T) (hb : B=imagPart D T)
    (hc : IsCoprime A B) (h3 : IsCoprime 3 R) : Splitting n R := by
  obtain ⟨t,ht,hz⟩ := root_unity hc e
  constructor
  · refine ⟨T+D*t,?_⟩
    let L := 3*T*D^2+D^3*(t-1)
    refine (from_eq ?_).trans (((hz.add (ht.mul_left L)).add_right n).trans (from_eq ?_))
    · rw [ha,hb]
      unfold L realPart imagPart
      ring
    ring
  intro q hq d
  have hm : q%3≠0 := by
    intro he
    have eq := ((Nat.dvd_prime hq).mp (Nat.dvd_of_mod_eq_zero he)).resolve_left (by decide)
    subst q
    exact Int.prime_three.not_isUnit (h3.isUnit_of_dvd d)
  by_contra h1
  have hi : q%3=2 := by omega
  let _ : Fact q.Prime := ⟨hq⟩
  have et : (t:ZMod q)^2+t+1=0 := by
    simpa using (ZMod.intCast_eq_intCast_iff _ _ _).mpr (ht.of_dvd d)
  have eq : (t:ZMod q)=1 := (InertPrimeCancellation.cube_bijective hi).injective
    (by linear_combination ((t:ZMod q)-1)*et)
  have nt : (3:ZMod q)≠0 := by
    simpa using ResidualPadic.prime_ne_zero (p:=q) (q:=3) (by decide) (by omega)
  rw [eq] at et
  exact nt (by linear_combination et)

theorem Splitting.coprime (s : Splitting n R) (hp : Inert p) : IsCoprime p R := by
  apply (Int.prime_iff_natAbs_prime.mpr hp.prime).coprime_iff_not_dvd.mpr
  intro h
  have h1 := s.2 _ hp.prime (by simpa using h)
  have h2 := hp.rem
  omega

theorem Splitting.cube (s : Splitting n R) (m : ℤ) : CubeOn m n R := by
  intro q _ _ d
  obtain ⟨z,hz⟩ := s.1
  exact ⟨z,hz.of_dvd d⟩

#print axioms split_factor
end ThreeCubesResearch.GUCone.Approx.Fixed
