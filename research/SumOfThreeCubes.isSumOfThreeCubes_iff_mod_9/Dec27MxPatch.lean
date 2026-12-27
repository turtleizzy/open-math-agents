import Dec27MxChoice

/-! Patching the third coordinate, excluding all common primes away
from the original modulus. -/
namespace ThreeCubesResearch.GUCone.Approx

def Clean (m L z : ℤ) : Prop :=
  ∀ d : ℤ, IsCoprime m d → d∣L → d∣z → IsUnit d

variable {m n b c p q u v w B z : ℤ}

theorem avoid {L : ℤ} (h : L≠0) (w : ℤ) (m : ℤ) :
    ∃ z : ℤ, z≡w [ZMOD m] ∧ Clean m L z := by
  obtain ⟨a,b,e,ha,hb⟩ := part m h
  obtain ⟨z,hz,h₁⟩ := crt hb w 1
  have cp : IsCoprime b z := coprime_mod h₁ ⟨0,1,by ring⟩
  refine ⟨z,hz,?_⟩
  intro d hc hl hd
  have c1 : IsCoprime d L := by
    rw [e]
    exact (ha hc).symm.mul_right (coprime_factor cp.symm hd)
  exact c1.isUnit_of_dvd hl

theorem Choice.neq (o : Choice m n b c u v B p q w) :
    (n+3*(b*p))^2-(c*q)^3≠0 := by
  intro h
  apply o.primeQ.nonunit
  apply (o.nq.pow_right (n:=2)).isUnit_of_dvd
  rw [sub_eq_zero.mp h]
  exact dvd_pow (dvd_mul_left _ _) (by decide)

theorem Choice.patch (o : Choice m n b c u v B p q w) (z0 : ℤ) :
    ∃ z : ℤ, z≡z0 [ZMOD m] ∧ z≡w [ZMOD p] ∧
      q∣z^3+n+3*(b*p) ∧ Clean m ((n+3*(b*p))^2-(c*q)^3) z := by
  obtain ⟨y,hy⟩ := o.primeQ.cube (-(n+3*(b*p)))
  obtain ⟨a,am,ap⟩ := crt o.mp z0 w
  obtain ⟨b₁,e,hq⟩ := crt (o.mq.mul_left o.pq) a y
  obtain ⟨z,hz,cl⟩ := avoid o.neq b₁ (m*p*q)
  have h := (hz.of_dvd (dvd_mul_right _ _)).trans e
  have hp := (h.of_dvd (dvd_mul_left _ _)).trans ap
  have hq' := (((hz.of_dvd (dvd_mul_left _ _)).trans hq).pow 3).trans hy
  refine ⟨z,(h.of_dvd (dvd_mul_right _ _)).trans am,hp,?_,?_⟩
  · obtain ⟨i,hi⟩ := hq'.dvd
    exact ⟨-i,by linear_combination -hi⟩
  intro d hd hl dz
  have cp := coprime_mod hp o.wp
  have cq := root_unit o.nq.neg_right hq'
  exact cl d ((hd.mul_left (coprime_factor cp.symm dz).symm).mul_left
    (coprime_factor cq.symm dz).symm) hl dz

#print axioms Choice.patch
end ThreeCubesResearch.GUCone.Approx
