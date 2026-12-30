import Dec30QCDrawSieve

/-! Uniform selection of a finite family with a strict radical bound on simultaneous exceptions. -/
namespace ThreeCubesResearch.QC

namespace Draw

open Finset

variable {m : ℤ} {A : Anchor m} {M L : ℕ} {σ t β ε ρ : ℝ}

def Gap (σ : ℝ) {M : ℕ} (I : Finset (Fin M)) (q : Fin M → ℕ) :=
  (↑(∏ i ∈ I, q i):ℝ)^σ < (rad (∏ i ∈ I, q i):ℝ)

theorem rad_subset {n d : ℕ} (hn : 0 < n) (h : d ∣ n) : rad d ∣ rad n := by
  apply prod_dvd_prod_of_subset
  exact Nat.primeFactors_mono h hn.ne'

theorem rad_limit (hl : 0 < L) (I : Finset (Fin M)) (q : Fin M → ℕ)
    (h : ∀ i ∈ I, q i ∣ L) : rad (∏ i ∈ I, q i) ∣ L := by
  apply (Nat.prod_primeFactors_dvd_iff hl.ne').mpr
  intro p e
  obtain ⟨pr,d,_⟩ := Nat.mem_primeFactors.mp e
  obtain ⟨i,hi,g⟩ := (pr.prime.dvd_finsetProd_iff q).mp d
  exact Nat.mem_primeFactors.mpr ⟨pr,dvd_trans g (h i hi),hl.ne'⟩

theorem margin (M : ℕ) (hs : 0 < σ) (h : σ+3*β < 2) :
    ∃ t ε ρ : ℝ, 0 < t ∧ 0 < ε ∧ 0 < ρ ∧
      σ*t+3*β+3*ε = 2 ∧ 1+ρ*M < t := by
  let u := 2-σ-3*β
  have p : 0 < u := by unfold u; linarith
  let z := u/(2*σ)
  have g : 0 < z := by unfold z; positivity
  have a : σ*z=u/2 := by unfold z; field_simp
  refine ⟨1+z,u/6,z/(M+1),by positivity,by positivity,by positivity,?_,?_⟩
  · have f : u=2-σ-3*β := rfl
    linarith
  rw [add_lt_add_iff_left,div_mul_eq_mul_div]
  apply (div_lt_iff₀ (by positivity)).mpr
  linarith

theorem rare (A : Anchor m) (M : ℕ) (hs : 0 < σ) (h : σ+3*β < 2) :
    ∃ Q : ℕ, 1 < Q ∧ ∀ (K : Pack A) (w : K.Plan) (L : ℕ), 0 < L →
    ∃ f : Fin M → K.Sample L, ∀ I : Finset (Fin M), I.Nonempty → ∀ q : Fin M → ℕ,
      (∀ i ∈ I, Q ≤ q i ∧ q i ∣ L ∧
        ¬ Wide (q i) (w.u (f i)) (w.v (f i)) (cutoff β (q i))) → Gap σ I q := by
  classical
  obtain ⟨t,ε,ρ,tp,ep,rp,e,b⟩ := margin M hs h
  obtain ⟨H,hh,c⟩ := sieve b
  have hp := lt_of_lt_of_le zero_lt_one hh
  obtain ⟨Q,qp,g⟩ := envelope A ep e rp hp
  refine ⟨Q,qp,?_⟩
  intro K w L hl
  let X := K.Sample L
  let _ : Nonempty (Fin L) := ⟨⟨0,hl⟩⟩
  let E : ℕ → Finset X := fun q => w.thin L q (cutoff β q)
  let T (R : ℕ) := L.divisors.filter fun q => Q ≤ q ∧ rad q ∣ R
  let F (R) := score (σ*t) H E (T R)
  have pos (R) (d : R ∈ L.divisors) := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp d).1 hl
  have cost (R) (d : R ∈ L.divisors) : ∑ x, F R x ≤ 2*Fintype.card X*(R:ℝ)^ρ := by
    apply score_total (pos R d) rp
    apply g K w L R (pos R d)
    intro q u
    obtain ⟨v,y,r⟩ := mem_filter.mp u
    exact ⟨y,(Nat.mem_divisors.mp v).1,r⟩
  obtain ⟨f,low⟩ := c X L.divisors F pos
    (fun _ _ _ => zero_le_one.trans (score_min hp _ _ _ _)) cost
  refine ⟨f,?_⟩
  intro I hi q bad
  let n := ∏ i ∈ I, q i
  have np : 0 < n := prod_pos fun i hi' => lt_of_lt_of_le (by omega : 0 < Q) (bad i hi').1
  let R := rad n
  have dvd : R ∣ L := rad_limit hl I q fun i y => (bad i y).2.1
  have high : H*(n:ℝ)^(σ*t) ≤ ∏ i, F R (f i) := by
    apply score_high hh hi q
    intro i hi'
    obtain ⟨y,d,w'⟩ := bad i hi'
    exact ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨d,hl.ne'⟩,y,
      rad_subset np (dvd_prod_of_mem q hi')⟩,(w.mem_thin _).mpr w'⟩
  have k := lt_of_mul_lt_mul_left (high.trans_lt (low R
    (Nat.mem_divisors.mpr ⟨dvd,hl.ne'⟩))) hp.le
  rw [Real.rpow_mul (by positivity)] at k
  by_contra! hn
  exact k.not_ge (Real.rpow_le_rpow (by positivity) (not_lt.mp hn) tp.le)

#print axioms rare

end Draw

end ThreeCubesResearch.QC
