import Dec27IndexFactor

/-! Descent of a ternary cubic point from a field of degree prime to three. -/
namespace ThreeCubesResearch.CubicIndex
open Polynomial

noncomputable section
variable {K ι : Type*} [Field K] [Fintype ι] {p r : K[X]}
variable {w : ι → K} {l : ι → Fin 3 → K} {a : Fin 3 → K[X]}

theorem primitive (he : EmptyForm w l) (hp : Irreducible p) (ha : Hit w l p a)
    (hm : ∀ b, Hit w l p b → (form w l a).natDegree ≤ (form w l b).natDegree)
    (hr : Irreducible r) (hlt : r.natDegree < p.natDegree) :
    ∃ i, ¬r ∣ a i := by
  by_contra! hall
  choose b hb using hall
  have hf : form w l a=r^3*form w l b := by rw [funext hb]; exact scale _ _ _ _
  have hn := (ha.nonzero he).1
  rw [hf] at hn
  have hpr : ¬p ∣ r^3 := by
    intro h
    exact hlt.not_ge (natDegree_le_of_dvd (hp.prime.dvd_of_dvd_pow h) hr.ne_zero)
  have h1 : Hit w l p b := by
    refine ⟨(hp.prime.dvd_or_dvd (hf ▸ ha.1 : p ∣ r^3*form w l b)).resolve_left hpr,?_⟩
    obtain ⟨i,hi⟩ := ha.2
    exact ⟨i,fun ei => hi (by rw [hb]; exact dvd_mul_of_dvd_right ei _)⟩
  have h2 := hm b h1
  rw [hf,natDegree_mul (pow_ne_zero 3 hr.ne_zero) (right_ne_zero_of_mul hn),
    natDegree_pow] at h2
  have := hr.natDegree_pos
  omega

theorem descend (he : EmptyForm w l) (hp : Irreducible p) (hd : ¬3 ∣ p.natDegree)
    (ha : Hit w l p a) :
    ∃ (r : K[X]) (b : Fin 3 → K[X]), Irreducible r ∧ Hit w l r b ∧
      ¬3 ∣ r.natDegree ∧ r.natDegree < p.natDegree := by
  classical
  have hd0 : ∃ d, ∃ b, Hit w l p b ∧ (form w l b).natDegree=d := ⟨_,a,ha,rfl⟩
  obtain ⟨b,hb,hdeg⟩ := Nat.find_spec hd0
  have hm : ∀ c, Hit w l p c → (form w l b).natDegree ≤ (form w l c).natDegree :=
    fun c hc => hdeg.le.trans (Nat.find_min' hd0 ⟨c,hc,rfl⟩)
  obtain ⟨c,hc,hshort⟩ := ha.shorten hp hd
  have hlt := (hm c hc).trans_lt hshort
  obtain ⟨q,hq⟩ := hb.1
  obtain ⟨h0,h3⟩ := hb.nonzero he
  have hq0 : q≠0 := right_ne_zero_of_mul (hq ▸ h0 : p*q≠0)
  rw [hq,natDegree_mul hp.ne_zero hq0] at hlt h3
  obtain ⟨r,hr,hrq,hrd⟩ := prime_factor (q:=q) (by omega)
  have hlt' : r.natDegree < p.natDegree :=
    (natDegree_le_of_dvd hrq hq0).trans_lt (by omega)
  exact ⟨r,b,hr,⟨by rw [hq]; exact dvd_mul_of_dvd_right hrq _,
    primitive he hp hb hm hr hlt'⟩,hrd,hlt'⟩

theorem three_dvd (he : EmptyForm w l) (hp : Irreducible p) (ha : Hit w l p a) :
    3 ∣ p.natDegree := by
  induction hdeg : p.natDegree using Nat.strong_induction_on generalizing p a with
  | h d ih =>
    by_contra hd
    obtain ⟨r,b,hr,hb,hd',hlt⟩ := descend he hp (by rwa [hdeg]) ha
    exact hd' (ih _ (hlt.trans_eq hdeg) hr hb rfl)

#print axioms descend
#print axioms three_dvd

end
end ThreeCubesResearch.CubicIndex
