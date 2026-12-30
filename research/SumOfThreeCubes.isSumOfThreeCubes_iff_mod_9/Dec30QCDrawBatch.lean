import Dec30QCDrawBundle

/-! Coherent prefixes at arbitrary finite collections of moduli with one common constant. -/
namespace ThreeCubesResearch.QC

open Stride FX.Mesh

namespace Draw

variable {m c a b : ℤ} {A : Anchor m} {L M : ℕ} {β C σ : ℝ}

structure Prefix (m : ℤ) (L : ℕ) (T : ℕ → Vec) : Prop where
  small : ∀ q : ℕ, sz (T q) ≤ (q:ℤ)^2
  hit : ∀ q : ℕ, q ∣ L → (q:ℤ)^2 ∣ cube (T q)-m
  compat : ∀ q r : ℕ, r ∣ L → q ∣ r → ∀ j, T q j ≡ T r j [ZMOD (q:ℤ)]

theorem compress_all (hb : 0 ≤ β) (ht : 3*β ≤ 2) (hl : 0 < L) (z : c ≠ 0)
    (h : m ≠ 0) (cost : Budget m c C) {X : Vec}
    (t : (L:ℤ)^2 ∣ cube X-m) (e : Aligned ((L:ℤ)^2) c a b X) :
    ∃ T, Prefix m L T ∧ ∀ q : ℕ, q ∣ L → ¬ Guard C β q (T q) →
      C < (q:ℝ) ∧ ¬ Wide q a b (cutoff β q) := by
  have pick (q : ℕ) : ∃ v : Vec, sz v ≤ (q:ℤ)^2 ∧ (q ∣ L →
      (∀ i, v i ≡ X i [ZMOD (q:ℤ)]) ∧ (q:ℤ)^2 ∣ cube v-m ∧
      (¬ Guard C β q v → C < (q:ℝ) ∧ ¬ Wide q a b (cutoff β q))) := by
    by_cases d : q ∣ L
    · have p := Nat.pos_of_dvd_of_pos d hl
      have r := extent hb ht p
      have u : (q:ℤ) ∣ (L:ℤ) := Int.natCast_dvd_natCast.mpr d
      have f := dvd_trans u (dvd_pow_self (L:ℤ) (by decide : 2 ≠ 0))
      have g : Aligned q c a b X := ⟨e.1.of_dvd f,e.2.of_dvd f⟩
      obtain ⟨v,y,i,j,k⟩ := compressed z p r.h r.p r.small r.enough g
        (dvd_trans (pow_dvd_pow_of_dvd u 2) t)
      refine ⟨v,j,fun _ => ⟨y,i,fun ng => ⟨lt_of_not_ge (fun low =>
        ng (guard_easy r low j)),fun wide => ?_⟩⟩⟩
      exact ng (guard_good r z h cost wide (g.pull y) (dvd_trans (dvd_pow_self _ (by decide)) i)
        (k wide))
    exact ⟨0,by simp [sz],fun h' => (d h').elim⟩
  choose T f using pick
  refine ⟨T,⟨fun q => (f q).1,fun q d => ((f q).2 d).2.1,?_⟩,
    fun q d => ((f q).2 d).2.2⟩
  intro q r d u i
  exact (((f q).2 (dvd_trans u d)).1 i).trans ((((f r).2 d).1 i).symm.of_dvd
    (Int.natCast_dvd_natCast.mpr u))

theorem batches (h : Kit.GoodTarget m) (M : ℕ)
    (hb : 0 ≤ β) (hs : 0 < σ) (ht : σ+3*β < 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 0 < L → ∃ T : Fin M → ℕ → Vec,
      (∀ i, Prefix m L (T i)) ∧ ∀ I : Finset (Fin M), I.Nonempty → ∀ q : Fin M → ℕ,
      (∀ i ∈ I, q i ∣ L ∧ ¬ Guard C β (q i) (T i (q i))) → Gap σ I q := by
  obtain ⟨A⟩ := has_anchor h
  obtain ⟨Q,hq,g⟩ := rare A M hs ht
  obtain ⟨C,cp,k⟩ := funds m A.c Q
  have f : 0 < Q := by omega
  refine ⟨C,lt_of_lt_of_le (by positivity) cp,?_⟩
  intro L hl
  obtain ⟨w⟩ := (bundle A L).plan
  obtain ⟨u,v⟩ := g _ w (L^2) (pow_pos hl _)
  choose X x y using fun i => sampled hl w (u i)
  choose T e b using fun i => compress_all hb (by linarith) hl A.nz h.1 k (x i) (y i)
  refine ⟨T,e,?_⟩
  intro I hi q bad
  apply v I hi q
  intro i p
  obtain ⟨d,n⟩ := bad i p
  obtain ⟨j,r⟩ := b i (q i) d n
  exact ⟨Nat.cast_le.mp (cp.trans j.le),dvd_trans d (dvd_pow_self _ (by decide)),r⟩

#print axioms batches

end Draw

end ThreeCubesResearch.QC
