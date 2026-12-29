import Dec29FXMeshLine

/-! Numerical bounds for the linear-contact coefficients. -/
namespace ThreeCubesResearch.MeshSharp
open Stride XS MeshContact Finset

variable {T : ℕ → Vec} {n a b e f C D E : ℤ} {L : Equations}
  {S G Z : Finset ℕ} {V U v w X : Vec} {p t M r s : ℕ}

theorem form_bound (x : ∀ i, |X i| ≤ (t:ℤ)^r) (v : ∀ i, |V i| ≤ (t:ℤ)^s) :
    |polar X V| ≤ 3*(t:ℤ)^(r+2*s) := by
  have h := dot_bound x (Y := Square V) (fun i => height_square (v i))
  rw [mul_assoc,←pow_add] at h
  exact h

theorem cube_bound (x : ∀ i, |X i| ≤ (t:ℤ)^r) :
    |cube X| ≤ 3*(t:ℤ)^(r+2*r) := by
  rw [show cube X = polar X X by unfold cube polar; ring]
  exact form_bound x x

theorem coeff_bounds (ht : 100 ≤ t) (nt : |n| ≤ t)
    (x : ∀ i, |X i| ≤ (t:ℤ)^312) (v : ∀ i, |V i| ≤ (t:ℤ)^78) :
    |cube V| ≤ (t:ℤ)^235 ∧ |polar X V| ≤ (t:ℤ)^469 ∧
    |polar V X| ≤ (t:ℤ)^703 ∧ |cube X - n| ≤ (t:ℤ)^937 := by
  have le : (3:ℤ) ≤ t := by omega
  refine ⟨(cube_bound v).trans (weight_one le),
    (form_bound x v).trans (weight_one le),(form_bound v x).trans (weight_one le),?_⟩
  calc
    _ ≤ |cube X| + |n| := abs_sub _ _
    _ ≤ 3*(t:ℤ)^936 + (t:ℤ)^936 := add_le_add (cube_bound x)
      (nt.trans (le_self_pow₀ (by omega) (by decide)))
    _ = 4*(t:ℤ)^936 := by rw [show (4:ℤ)=3+1 by decide,add_mul,one_mul]
    _ ≤ _ := weight_one (by omega)

theorem direct_bounds (ht : 100 ≤ t) (ha : |a| ≤ (t:ℤ)^235)
    (hb : |b| ≤ (t:ℤ)^469) (he : |e| ≤ (t:ℤ)^703) (hf : |f| ≤ (t:ℤ)^937) :
    |2*(b^2-a*e)| ≤ (t:ℤ)^939 ∧ |a*f-b*e| ≤ (t:ℤ)^1173 := by
  constructor
  · rw [abs_mul,abs_of_pos (by decide : (0:ℤ) < 2)]
    calc
      _ ≤ 2*(|b^2| + |a*e|) :=
        mul_le_mul_of_nonneg_left (abs_sub _ _) (by decide)
      _ ≤ 2*((t:ℤ)^938 + (t:ℤ)^938) :=
        mul_le_mul_of_nonneg_left (add_le_add (height_square hb) (height_prod ha he))
          (by decide)
      _ = 4*(t:ℤ)^938 := by rw [←two_mul,←mul_assoc]; rfl
      _ ≤ _ := weight_one (by omega)
  · apply (abs_sub _ _).trans
    apply (add_le_add (height_prod ha hf) (height_prod hb he)).trans
    change (t:ℤ)^1172 + (t:ℤ)^1172 ≤ _
    rw [←two_mul]
    exact weight_one (by omega)

theorem Low.lined (tp : 2 ≤ t) (x : ∀ i, |X i| ≤ (t:ℤ)^312)
    (v : ∀ i, |V i| ≤ (t:ℤ)^78)
    (d : D ≠ 0) (bd : |D| ≤ (t:ℤ)^939) (be : |E| ≤ (t:ℤ)^1173) :
    Low (ratio (Square (MeshSharp.lined X V D E)) (D^2)) t := by
  have h (i : Fin 3) : |MeshSharp.lined X V D E i| ≤ (t:ℤ)^1252 := by
    simp only [MeshSharp.lined, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    apply (abs_add_le _ _).trans
    apply (add_le_add (height_prod bd (x i)) (height_prod be (v i))).trans
    change (t:ℤ)^1251 + (t:ℤ)^1251 ≤ _
    rw [←two_mul]
    exact weight_one (by exact_mod_cast tp)
  exact ⟨_,_,pow_ne_zero 2 d,(height_square bd).trans (height_mono tp (by decide)),
    fun i => (height_square (h i)).trans (height_mono tp (by decide)),rfl⟩

theorem degenerate_row (ps : PrimeSet Z n M) (len : 20 ≤ Z.card)
    (tp : 2 ≤ t) (he : |e| ≤ (t:ℤ)^703) (hf : |f| ≤ (t:ℤ)^937)
    (raw : ∀ p ∈ Z, LineHit T t p X V a b e f)
    (zero : a = 0) (bad : 2*(b^2-a*e) = 0) :
    f = 0 := by
  have bz : b = 0 := by
    rw [zero,zero_mul,sub_zero] at bad
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp bad).resolve_left (by decide))
  have ez : e = 0 := by
    apply forced ps len (w := 51) (by omega : 0 < t) _
      (he.trans_lt (height_lt tp (by decide)))
    intro p hp
    obtain ⟨_,k,l,_,b0,_,_,_,d⟩ := raw p hp
    exact ⟨k,b0,by simpa [rowDeriv,zero,bz] using d⟩
  apply forced ps len (w := 51) (by omega : 0 < t) _
    (hf.trans_lt (height_lt tp (by decide)))
  intro p hp
  obtain ⟨_,k,l,_,b0,_,_,d,_⟩ := raw p hp
  exact ⟨k,b0,by simpa [rowCubic,zero,bz,ez] using d⟩

theorem line_candidate (family : Family n C T)
    (ps : PrimeSet S n M) (ht : 100 ≤ t) (hm : M^2 ≤ t)
    (sub : Z ⊆ S) (len : S.card ≤ 9*Z.card)
    (x : ∀ i, |X i| ≤ (t:ℤ)^312) (v : ∀ i, |V i| ≤ (t:ℤ)^78)
    (d : D ≠ 0) (bd : |D| ≤ (t:ℤ)^939) (be : |E| ≤ (t:ℤ)^1173)
    (tiny : |D| < (t:ℤ)^(r*40))
    (raw : ∀ p ∈ Z, Accurate T p t (r+19) (lined X V D E) D) :
    Winner T S t := by
  have tp : 2 ≤ t := by omega
  obtain ⟨Z',sub',size,ok⟩ := clean_sites family (ps.subset sub) tp hm d tiny raw
  exact ⟨Z',_,sub'.trans sub,by omega,Low.lined tp x v d bd be,ok⟩

theorem Common.line (c : Common T n t S L) (family : Family n C T)
    (ps : PrimeSet S n M) (len : 200 ≤ S.card) (hn : ¬Represented n)
    (ht : 100 ≤ t) (hm : M^2 ≤ t) (nt : |n| ≤ t)
    (u : Slice T n t G L) (sv : v ∈ u.rows) (nv : v ≠ 0)
    (par : ∀ w ∈ u.rows, cross v w = 0) :
    Winner T S t := by
  have tp : 2 ≤ t := by omega
  obtain ⟨V,Z,bv,sub,big,raw⟩ := c.line_sites tp u sv nv par
  have enough := c.many
  have zs : S.card ≤ 9*Z.card := by omega
  obtain ⟨ha,hb,he,hf⟩ := coeff_bounds ht nt u.size bv
  obtain ⟨d,e⟩ := direct_bounds ht ha hb he hf
  by_cases ok : 2*((polar u.base V)^2 - cube V*polar V u.base) = 0
  · by_cases z : cube V = 0
    · have q := degenerate_row (ps.subset sub) (by omega) tp he hf raw z ok
      exact (hn ⟨u.base 0,u.base 1,u.base 2,sub_eq_zero.mp q⟩).elim
    · have b' : |-polar u.base V| ≤ (t:ℤ)^1173 := by
        rw [abs_neg]
        exact hb.trans (height_mono tp (by decide))
      exact line_candidate family ps ht hm sub zs u.size bv z
        (ha.trans (height_mono tp (by decide))) b'
        (ha.trans_lt (height_lt tp (by decide : 235 < 6*40)))
        (fun p hp => (raw p hp).triple tp (ps p (sub hp)).1 ok)
  · exact line_candidate family ps ht hm sub zs u.size bv ok d e
      (d.trans_lt (height_lt tp (by decide : 939 < 32*40)))
      (fun p hp => (raw p hp).direct)

theorem Common.winner (c : Common T n t S L) (family : Family n C T)
    (ps : PrimeSet S n M) (len : 200 ≤ S.card) (hn : ¬Represented n)
    (ht : 100 ≤ t) (hm : M^2 ≤ t) (nt : |n| ≤ t) (pr : proper L) :
    Winner T S t := by
  have enough := c.many
  obtain ⟨G,hg⟩ := card_pos.mp (show 0 < c.sets.card by omega)
  obtain ⟨u⟩ := c.data G hg
  by_cases all : allNormals L
  · exact c.point family ps (by omega) u all
  obtain ⟨v,hv,nv⟩ := u.toModel.varies all
  by_cases par : ∀ w ∈ u.rows, cross v w = 0
  · exact c.line family ps len hn ht hm nt u hv nv par
  push Not at par
  exact c.plane family ps ht nt u hg pr ⟨v,hv,par⟩

#print axioms direct_bounds
#print axioms degenerate_row
#print axioms Common.line
#print axioms Common.winner

end ThreeCubesResearch.MeshSharp
