import OMAStatements.S_oeis_a167485
import Mathlib

/-!
# Initial sums of divisors

Formal proof by @turtleizzy.

Jimmy Fraiture established the classification in April 2026 using a consequence
of Helfgott's ternary Goldbach theorem and prime subset intervals.
See https://www.erdosproblems.com/forum/thread/1054#post-5486 .
Hyunsik Chae and Principia Math formalized the analytic argument conditionally
on its cited inputs. See https://github.com/PrincipiaMathOrg/math-solutions/blob/main/erdos1054/ep1054/VERIFICATION.md .
The elementary proof below gives a separate route through the infinite range.

A subset of primes in an interval [b,T] with T < b² gives the first divisors
of its product, together with one. We establish complete intervals of subset
sums by combining equal-gap pairs, a congruence class with many primes, and a
reserve of units modulo the gap. Bertrand's postulate extends the intervals
up to the next scale. A checked table of Lucas primality certificates and an
exact subset-sum calculation cover the finite range.
-/

namespace A167485

/-- The intervals from the large-scale construction cover every unshifted
subset-sum target from the first left endpoint onwards. -/
theorem dyadic_cover {R : ℕ → Prop}
    (high : ∀ h : ℕ, 128 ≤ h → ∀ s : ℕ, (2^h)^2 ≤ s → s ≤ 4*(2^h)^2 → R s)
    {s : ℕ} (hs : 2^256 ≤ s) : R s := by
  let h := Nat.log 4 s
  have hh : 128 ≤ h := Nat.le_log_of_pow_le (by decide) (show 4^128 ≤ s by exact hs)
  have hpow : (4:ℕ)^h = (2^h)^2 := by
    calc
      (4:ℕ)^h = (2^2)^h := by norm_num
      _ = 2^(2*h) := (pow_mul ..).symm
      _ = 2^(h*2) := by rw [Nat.mul_comm]
      _ = (2^h)^2 := pow_mul ..
  apply high h hh s
  · rw [← hpow]
    exact Nat.pow_log_le_self 4 ((by positivity : 0 < (2:ℕ)^256).trans_le hs).ne'
  · rw [← hpow, Nat.mul_comm, ← pow_succ]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 4) s).le

end A167485

namespace A167485

open Finset

private theorem escapes_translation {d : ℕ} [NeZero d] {S : Finset (ZMod d)}
    (hS : S.Nonempty) (hne : S ≠ univ) {p : ℕ} (hp : p.Coprime d) :
    ∃ x ∈ S, x + (p : ZMod d) ∉ S := by
  classical
  by_contra! closed
  obtain ⟨x, hx⟩ := hS
  obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime p d).mpr hp
  have iter (k : ℕ) : x + (k : ZMod d) * p ∈ S := by
    induction k with
    | zero => simpa using hx
    | succ k ih => simpa [Nat.cast_succ, add_mul, add_assoc] using closed _ ih
  apply hne
  apply eq_univ_of_forall
  intro y
  let z := (y-x) * (↑u⁻¹ : ZMod d)
  have hz := iter z.val
  rw [ZMod.natCast_zmod_val, ← hu] at hz
  simpa [z, mul_assoc] using hz

private theorem residues_grow {d : ℕ} [NeZero d] (P : Finset ℕ)
    (units : ∀ p ∈ P, p.Coprime d) :
    let S := P.subsetSum.image (fun x : ℕ => (x : ZMod d))
    S = univ ∨ P.card + 1 ≤ S.card := by
  classical
  induction P using Finset.induction_on with
  | empty => simp [Finset.subsetSum]
  | @insert p P hnew ih =>
    let S := P.subsetSum.image (fun x : ℕ => (x : ZMod d))
    let T := (insert p P).subsetSum.image (fun x : ℕ => (x : ZMod d))
    have hsub : S ⊆ T := image_mono _ (subsetSum_mono (subset_insert _ _))
    change T = univ ∨ (insert p P).card + 1 ≤ T.card
    by_cases hfull : S = univ
    · exact Or.inl <| univ_subset_iff.mp (hfull ▸ hsub)
    have hsize : P.card + 1 ≤ S.card :=
      (ih fun q hq => units q (mem_insert_of_mem hq)).resolve_left hfull
    obtain ⟨w, hw, hmiss⟩ := escapes_translation (S := S)
      ((subsetSum_nonempty).image _) hfull (units p (mem_insert_self ..))
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hw
    have hadded : (n : ZMod d) + p ∈ T := by
      refine mem_image.mpr ⟨p+n, ?_, by push_cast; ring⟩
      obtain ⟨A, hA, rfl⟩ := mem_subsetSum_iff.mp hn
      exact mem_subsetSum_iff.mpr ⟨insert p A, insert_subset_insert _ hA,
        sum_insert (fun h => hnew (hA h))⟩
    have hcard := card_le_card (insert_subset hadded hsub)
    rw [card_insert_of_notMem hmiss] at hcard
    rw [card_insert_of_notMem hnew]
    exact Or.inr (by omega)

theorem subset_sum_residue {d : ℕ} [NeZero d] (P : Finset ℕ)
    (units : ∀ p ∈ P, p.Coprime d) (size : d ≤ P.card + 1) (r : ZMod d) :
    ∃ n ∈ P.subsetSum, (n : ZMod d) = r := by
  classical
  have hfull : P.subsetSum.image (fun x : ℕ => (x : ZMod d)) = univ := by
    rcases residues_grow P units with h | h
    · exact h
    · apply eq_univ_of_card
      have hc := card_le_univ (P.subsetSum.image (fun x : ℕ => (x : ZMod d)))
      rw [ZMod.card] at hc ⊢
      omega
  exact mem_image.mp (hfull ▸ mem_univ r)

end A167485

namespace A167485

open Finset

theorem subset_sum_disjoint {P Q : Finset ℕ} {a b : ℕ} (dis : Disjoint P Q)
    (ha : a ∈ P.subsetSum) (hb : b ∈ Q.subsetSum) : a+b ∈ (P ∪ Q).subsetSum := by
  obtain ⟨U,hU,rfl⟩ := mem_subsetSum_iff.mp ha
  obtain ⟨V,hV,rfl⟩ := mem_subsetSum_iff.mp hb
  exact mem_subsetSum_iff.mpr ⟨U ∪ V, union_subset_union hU hV, sum_union (dis.mono hU hV)⟩

private theorem bounded_subset_of_steps {ι : Type*} [DecidableEq ι] (I : Finset ι)
    (v : ι → ℕ) (L : ℕ) (hv : ∀ i ∈ I, v i ≤ L+1) :
    ∀ t ≤ L + ∑ i ∈ I, v i, ∃ l ≤ L, ∃ J ⊆ I, t = l + ∑ i ∈ J, v i := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    intro t ht
    rw [sum_insert hi] at ht
    specialize ih (fun k hk => hv k (mem_insert_of_mem hk))
    by_cases h : t ≤ L + ∑ j ∈ I, v j
    · obtain ⟨l,hl,J,hJ,hidx⟩ := ih t h
      exact ⟨l,hl,J,hJ.trans (subset_insert ..),hidx⟩
    · have he := hv i (mem_insert_self ..)
      obtain ⟨l,hl,J,hJ,hidx⟩ := ih (t-v i) (by omega)
      refine ⟨l,hl,insert i J,insert_subset_insert _ hJ,?_⟩
      rw [sum_insert (fun h => hi (hJ h))]
      omega

theorem extend_pairs {ι : Type*} [DecidableEq ι] (I : Finset ι) (low high v : ι → ℕ)
    (P : Finset ℕ) (a d L : ℕ) (base : ∀ t ≤ L, a+d*t ∈ P.subsetSum)
    (step : ∀ i ∈ I, high i = low i + d*v i) (hsize : ∀ i ∈ I, v i ≤ L+1)
    (il : Set.InjOn low I) (ih : Set.InjOn high I)
    (cross : Disjoint (I.image low) (I.image high))
    (free : Disjoint P (I.image low ∪ I.image high)) :
    ∀ t ≤ L + ∑ i ∈ I, v i,
      a + (∑ i ∈ I, low i) + d*t ∈ (P ∪ (I.image low ∪ I.image high)).subsetSum := by
  classical
  intro t ht
  obtain ⟨l,hl,J,hJ,rfl⟩ := bounded_subset_of_steps I v L hsize t ht
  let U := (I \ J).image low
  let V := J.image high
  have hd : Disjoint U V := cross.mono (image_mono _ sdiff_subset) (image_mono _ hJ)
  have hsum : (∑ p ∈ U ∪ V, p) = (∑ i ∈ I, low i) + d*(∑ i ∈ J, v i) := by
    rw [sum_union hd, Finset.sum_image (il.mono (by exact sdiff_subset)), Finset.sum_image (ih.mono (by exact hJ))]
    have heq : (∑ i ∈ J, high i) = ∑ i ∈ J, (low i + d*v i) :=
      sum_congr rfl (fun i hi => step i (hJ hi))
    rw [heq,sum_add_distrib, ← mul_sum, ← add_assoc, sum_sdiff hJ]
  have hpairs : (∑ i ∈ I, low i) + d*(∑ i ∈ J, v i) ∈ (I.image low ∪ I.image high).subsetSum :=
    mem_subsetSum_iff.mpr ⟨U ∪ V, union_subset_union (image_mono _ sdiff_subset) (image_mono _ hJ),hsum⟩
  convert subset_sum_disjoint free (base l hl) hpairs using 1
  ring

theorem fill_residues {d : ℕ} [NeZero d] (P R : Finset ℕ) (a L X : ℕ)
    (ap : ∀ t ≤ L, a+d*t ∈ P.subsetSum) (free : Disjoint P R)
    (units : ∀ p ∈ R, p.Coprime d) (size : R.card = d) (bound : ∀ p ∈ R, p ≤ X) :
    ∀ n, a+d*X ≤ n → n ≤ a+d*L → n ∈ (P ∪ R).subsetSum := by
  intro n hlo hhi
  obtain ⟨s,hs,hcon⟩ := subset_sum_residue R units (by omega) ((n : ZMod d)-a)
  have hbound : s ≤ d*X := by
    obtain ⟨V,hV,rfl⟩ := mem_subsetSum_iff.mp hs
    calc
      (∑ i ∈ V, i) ≤ ∑ _i ∈ V, X := sum_le_sum fun i hi => bound i (hV hi)
      _ = V.card*X := by simp
      _ ≤ d*X := Nat.mul_le_mul_right _ (size ▸ card_le_card hV)
  have hle : a+s ≤ n := by omega
  have hcon' : a+s ≡ n [MOD d] := (ZMod.natCast_eq_natCast_iff ..).mp (by push_cast; rw [hcon]; ring)
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' hle).mp hcon'
  have he : a+d*t+s=n := by omega
  have hpos := NeZero.pos d
  have hidx : t ≤ L := by
    exact Nat.le_of_mul_le_mul_left (show d*t ≤ d*L by omega) hpos
  exact he ▸ subset_sum_disjoint free (ap t hidx) hs

end A167485

namespace A167485

open Finset

private theorem inc_gap {c : ℕ} (f : Fin c → ℕ) (hf : StrictMono f) (i : Fin c) :
    ∀ k (hk : i.val+k<c), f i+k ≤ f ⟨i.val+k,hk⟩ := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro hk
    have hk' : i.val+k<c := by omega
    have hlt := hf (show (⟨i.val+k,hk'⟩ : Fin c) < ⟨i.val+(k+1),hk⟩ by exact Nat.lt_succ_self _)
    exact (Nat.succ_le_succ (ih hk')).trans hlt

theorem large_pairs (Q : Finset ℕ) (X K d J : ℕ) (hK : 0<K) (hd : 0<d)
    (bound : ∀ p ∈ Q, p ≤ X) (capacity : d*(X/d/K+1)*(2*J) ≤ Q.card) :
    ∃ lo hi v : Fin J → ℕ,
      Function.Injective lo ∧ Function.Injective hi ∧
      Disjoint (univ.image lo) (univ.image hi) ∧
      (∀ i, lo i ∈ Q ∧ hi i ∈ Q ∧ hi i = lo i+d*v i ∧ J ≤ v i ∧ v i ≤ K) := by
  classical
  let bins := (range d) ×ˢ (range (X/d/K+1))
  let classify (p : ℕ) := (p%d,p/d/K)
  have maps (p : ℕ) (hp : p ∈ Q) : classify p ∈ bins := by
    exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hd), mem_range.mpr
      (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.div_le_div_right (bound p hp))))⟩
  have hbins : bins.Nonempty := ⟨(0,0),by simp [bins,hd]⟩
  obtain ⟨y,_,hcount⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to maps hbins
    (show bins.card*(2*J) ≤ Q.card by simpa [bins] using capacity)
  let C := Q.filter (fun p => classify p = y)
  let atIdx := C.orderEmbOfFin rfl
  have mem (i : Fin C.card) : atIdx i ∈ C := C.orderEmbOfFin_mem rfl i
  have rem (i : Fin C.card) : atIdx i % d = y.1 := congrArg Prod.fst (mem_filter.mp (mem i)).2
  have div (i : Fin C.card) : atIdx i / d / K = y.2 := congrArg Prod.snd (mem_filter.mp (mem i)).2
  let den (i : Fin C.card) := atIdx i/d
  have hden : StrictMono den := by
    intro i j hij
    have hlt := atIdx.strictMono hij
    have hle : den i ≤ den j := Nat.div_le_div_right hlt.le
    refine lt_of_le_of_ne hle fun eq => hlt.ne ?_
    have a := Nat.div_add_mod (atIdx i) d
    have b := Nat.div_add_mod (atIdx j) d
    change atIdx i/d = atIdx j/d at eq
    rw [eq, rem i] at a
    rw [rem j] at b
    omega
  have hc : 2*J ≤ C.card := hcount
  let left (i : Fin J) : Fin C.card := ⟨i.val,by omega⟩
  let right (i : Fin J) : Fin C.card := ⟨i.val+J,by omega⟩
  let lo (i : Fin J) := atIdx (left i)
  let hi (i : Fin J) := atIdx (right i)
  let v (i : Fin J) := den (right i)-den (left i)
  refine ⟨lo,hi,v, (atIdx.injective.comp ?_), (atIdx.injective.comp ?_), ?_, ?_⟩
  · exact fun a b h => Fin.ext (congrArg (fun z : Fin C.card => z.val) h)
  · intro a b h
    have h' := congrArg Fin.val h
    exact Fin.ext (Nat.add_right_cancel h')
  · apply disjoint_left.mpr
    intro z hz1 hz2
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz1
    obtain ⟨j,_,he⟩ := mem_image.mp hz2
    have his := congrArg Fin.val (atIdx.injective he)
    change j.val+J=i.val at his
    omega
  · intro i
    refine ⟨(mem_filter.mp (mem _)).1,(mem_filter.mp (mem _)).1,?_⟩
    have hgap := inc_gap den hden (left i) J (show i.val+J<C.card by omega)
    change den (left i)+J ≤ den (right i) at hgap
    have hdif : den (left i)+v i = den (right i) := by dsimp [v]; omega
    have multiply := congrArg (d*·) hdif
    rw [Nat.mul_add] at multiply
    have al := Nat.div_add_mod (lo i) d
    have ar := Nat.div_add_mod (hi i) d
    change d*den (left i)+lo i%d = lo i at al
    change d*den (right i)+hi i%d = hi i at ar
    have al' : lo i%d=y.1 := rem _
    have ar' : hi i%d=y.1 := rem _
    have kl := Nat.div_add_mod (den (left i)) K
    have kr := Nat.div_add_mod (den (right i)) K
    have kl' : den (left i)/K=y.2 := div _
    have kr' : den (right i)/K=y.2 := div _
    rw [kl'] at kl
    rw [kr'] at kr
    have klmod := Nat.mod_lt (den (left i)) hK
    have krmod := Nat.mod_lt (den (right i)) hK
    exact ⟨by omega,by omega,by omega⟩

end A167485

namespace A167485

open Finset

theorem interval_seed (P B : Finset ℕ) (X d K J : ℕ)
    (hd : 0 < d) (hK : 0 < K) (hJ : 4*X ≤ J^2)
    (bound : ∀ p ∈ P, p ≤ X) (units : ∀ p ∈ P, p.Coprime d)
    (cardB : B.card = K) (lowerB : B ⊆ P) (upperB : B.image (·+d) ⊆ P)
    (crossB : Disjoint B (B.image (·+d)))
    (cap : 2*K + d + d*(X/d/K+1)*(2*J) ≤ P.card) (budget : K+J+d ≤ X) :
    ∃ a ≤ X^2, ∀ n, a ≤ n → n ≤ a+2*X → n ∈ P.subsetSum := by
  classical
  let U := B ∪ B.image (·+d)
  let a₀ := ∑ p ∈ B, p
  have Usub : U ⊆ P := union_subset lowerB upperB
  have Ucard : U.card = 2*K := by
    rw [show U.card=B.card+(B.image (·+d)).card from card_union_of_disjoint crossB,
      card_image_of_injective _ (add_left_injective d),cardB]
    omega
  have ap1 : ∀ t ≤ K, a₀+d*t ∈ U.subsetSum := by
    intro t ht
    have first := extend_pairs B id (·+d) (fun _ => 1) ∅ 0 d 0 (by simp)
      (by simp) (by simp) Function.injective_id.injOn (add_left_injective d).injOn
      (by simpa using crossB) (by simp)
    simpa [a₀,U,cardB] using first t (by simpa [cardB] using ht)
  have cardUnused : (P \ U).card = P.card-2*K := by rw [card_sdiff_of_subset Usub,Ucard]
  obtain ⟨R, hR, hRc⟩ := exists_subset_card_eq (s := P \ U) (n := d) (by omega)
  let Q := (P \ U) \ R
  have Qcard : Q.card = P.card-2*K-d := by rw [show Q.card=(P \ U).card-R.card from card_sdiff_of_subset hR,hRc,cardUnused]
  have Qsub : Q ⊆ P := sdiff_subset.trans sdiff_subset
  obtain ⟨lo,hi,v,il,ih,hcross,props⟩ := large_pairs Q X K d J hK hd
    (fun p hp => bound p (Qsub hp)) (by omega)
  let V := univ.image lo ∪ univ.image hi
  have Vsub : V ⊆ Q := by
    intro p hp
    rcases mem_union.mp hp with h | h
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact (props i).1
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact (props i).2.1
  have UV : Disjoint U V := by
    refine disjoint_left.mpr fun p hp hv => ?_
    exact (mem_sdiff.mp (mem_sdiff.mp (Vsub hv)).1).2 hp
  let A := a₀ + ∑ i, lo i
  let L := K + ∑ i, v i
  have ap : ∀ t ≤ L, A+d*t ∈ (U ∪ V).subsetSum :=
    extend_pairs univ lo hi v U a₀ d K ap1 (fun i _ => (props i).2.2.1)
      (fun i _ => (Nat.le_succ_of_le (props i).2.2.2.2)) il.injOn ih.injOn hcross UV
  have Rfree : Disjoint (U ∪ V) R := by
    refine disjoint_left.mpr fun p hp hr => ?_
    rcases mem_union.mp hp with h | h
    · exact (mem_sdiff.mp (hR hr)).2 h
    · exact (mem_sdiff.mp (Vsub h)).2 hr
  have Rsub : R ⊆ P := hR.trans sdiff_subset
  have totalSub : U ∪ V ∪ R ⊆ P := union_subset (union_subset Usub (Vsub.trans Qsub)) Rsub
  have width : 4*X ≤ L := by
    have inc : (∑ _i : Fin J, J) ≤ ∑ i : Fin J, v i := sum_le_sum fun i _ => (props i).2.2.2.1
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at inc
    dsimp [L]
    rw [pow_two] at hJ
    omega
  have hA : A+d*X ≤ X^2 := by
    have lb : a₀ ≤ ∑ _p ∈ B, X := sum_le_sum fun p hp => bound _ (lowerB hp)
    have hb : (∑ i, lo i) ≤ ∑ _i : Fin J, X := sum_le_sum fun i _ => bound _ (Qsub (props i).1)
    simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,cardB] at lb hb
    dsimp [A]
    calc
      _ ≤ K*X+J*X+d*X := by omega
      _ = (K+J+d)*X := by ring
      _ ≤ X^2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ budget
  refine ⟨A+d*X,hA,?_⟩
  intro n hlo hhi
  let _ : NeZero d := ⟨by omega⟩
  apply subsetSum_mono totalSub
  apply fill_residues (U ∪ V) R A L X ap Rfree (fun p hp => units p (Rsub hp)) hRc
    (fun p hp => bound p (Rsub hp)) n hlo
  have hw := Nat.mul_le_mul_left d width
  have hx : X ≤ d*X := Nat.le_mul_of_pos_left _ hd
  nlinarith

end A167485

namespace A167485

open Finset

theorem pi_dyadic (h : ℕ) (hh : 3 ≤ h) :
    2^h ≤ 2 * h * Nat.primeCounting (2^h) := by
  obtain ⟨k,rfl⟩ : ∃ k, h = k+1 := ⟨h-1,by omega⟩
  let n : ℕ := 2^k
  have hn : 4 ≤ n := by
    change 2^2 ≤ 2^k
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hX : 2*n = 2^(k+1) := by simp [n,pow_succ, Nat.mul_comm]
  have hlow : 2^n ≤ n.centralBinom := by
    have h := Nat.four_pow_lt_mul_centralBinom n hn
    have h4 : 4^n = (2^n)^2 := by rw [← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]
    rw [h4] at h
    have hn2 : n ≤ 2^n := Nat.lt_two_pow_self.le
    by_contra! hbad
    nlinarith [Nat.mul_le_mul hn2 hbad.le]
  let S := (range (2*n+1)).filter Nat.Prime
  have hprod : (∏ p ∈ S, p ^ n.centralBinom.factorization p) = n.centralBinom := by
    apply Eq.trans _ (Nat.prod_pow_factorization_centralBinom n)
    apply prod_filter_of_ne
    intro p _ hp
    contrapose! hp
    rw [Nat.factorization_eq_zero_of_not_prime n.centralBinom hp, pow_zero]
  have hupper : n.centralBinom ≤ (2*n)^S.card := by
    rw [← hprod, ← Finset.prod_const]
    exact Finset.prod_le_prod' fun p _ => Nat.pow_factorization_choose_le (by omega : 0 < 2*n)
  have hcard : S.card = Nat.primeCounting (2^(k+1)) := by
    simp [S, hX, Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  have hcmp := hlow.trans hupper
  rw [hX, ← Nat.pow_mul, hcard] at hcmp
  have hexp : n ≤ (k+1)*Nat.primeCounting (2^(k+1)) := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hcmp
  rw [← hX]
  rw [← hX] at hexp
  nlinarith

end A167485

namespace A167485

open Finset

private theorem prime_count_le_lower_add (u X : ℕ) :
    Nat.primeCounting X ≤ u + ((Ioc u X).filter Nat.Prime).card := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  have hin : X.primesLE ⊆ Icc 1 u ∪ (Ioc u X).filter Nat.Prime := by
    intro p hp
    obtain ⟨hpX, hprime⟩ := Nat.mem_primesLE.mp hp
    by_cases hu : p ≤ u
    · exact mem_union_left _ (mem_Icc.mpr ⟨hprime.one_le, hu⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, hpX⟩, hprime⟩)
  exact (card_le_card hin).trans (by simpa using card_union_le (Icc 1 u) ((Ioc u X).filter Nat.Prime))

theorem prime_window_lower {h : ℕ} (hh : 3 ≤ h) :
    let X := 2^h
    let P := (Ioc (X/(4*h)) X).filter Nat.Prime
    X ≤ 4*h*P.card := by
  let X := 2^h
  let u := X/(4*h)
  let P := (Ioc u X).filter Nat.Prime
  change X ≤ 4*h*P.card
  have hc := prime_count_le_lower_add u X
  change Nat.primeCounting X ≤ u + P.card at hc
  have hm := Nat.mul_le_mul_left (2*h) hc
  have hmu : 4*h*u ≤ X := Nat.mul_div_le X (4*h)
  have hpi := pi_dyadic h hh
  change X ≤ 2*h*Nat.primeCounting X at hpi
  nlinarith only [hpi,hm,hmu]

theorem prime_tail_lower {h t : ℕ} (ht : 3 ≤ t) (hy : 5*(2^h)*(2*t) ≤ 2^t) :
    4*(2^h)^2 ≤ ∑ p ∈ (Ioc (2^h) (2^t)).filter Nat.Prime, p := by
  let X := 2^h
  let Y := 2^t
  let R := (Ioc X Y).filter Nat.Prime
  have hhi : 5*X ≤ Nat.primeCounting Y := Nat.le_of_mul_le_mul_right
    (show 5*X*(2*t) ≤ Nat.primeCounting Y*(2*t) by
      simpa [Y,Nat.mul_comm (2*t)] using hy.trans (pi_dyadic t ht)) (by omega)
  have hcard := prime_count_le_lower_add X Y
  change Nat.primeCounting Y ≤ X + R.card at hcard
  have hr : 4*X ≤ R.card := by omega
  calc
    4*X^2 = 4*X*X := by ring
    _ ≤ R.card*X := Nat.mul_le_mul_right X hr
    _ = ∑ _p ∈ R, X := by simp
    _ ≤ _ := sum_le_sum fun p hp => (mem_Ioc.mp (mem_filter.mp hp).1).1.le

end A167485

namespace A167485
open Finset

private lemma separate_pairs (P : Finset ℕ) (d K : ℕ) (hd : 0 < d)
    (hc : 2*K ≤ (P.filter fun p => p+d ∈ P).card) :
    ∃ B : Finset ℕ, B.card = K ∧ B ⊆ P ∧ (B.image (· + d)) ⊆ P ∧
      Disjoint B (B.image (· + d)) := by
  classical
  let C := P.filter fun p => p+d ∈ P
  let E := C.filter fun p => p/d % 2 = 0
  let O := C.filter fun p => ¬p/d % 2 = 0
  have hEO : E.card + O.card = C.card := by
    simpa [E,O] using (Finset.card_filter_add_card_filter_not
      (s:=C) (p:=fun p => p/d%2=0))
  have pick (S : Finset ℕ) (hS : S ⊆ C) (hc' : K ≤ S.card)
      (same : ∀ p ∈ S, ∀ q ∈ S, p/d%2=q/d%2) :
      ∃ B : Finset ℕ, B.card = K ∧ B ⊆ P ∧ (B.image (· + d)) ⊆ P ∧
        Disjoint B (B.image (· + d)) := by
    obtain ⟨B,hB,hnum⟩ := Finset.exists_subset_card_eq hc'
    have hb (p : ℕ) (hp : p ∈ B) := Finset.mem_filter.mp (hS (hB hp))
    refine ⟨B,hnum,fun p hp => (hb p hp).1,?_,?_⟩
    · intro p hp
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
      exact (hb q hq).2
    · rw [Finset.disjoint_left]
      intro y hy him
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp him
      have hz := same q (hB hq) (q+d) (hB hy)
      rw [Nat.add_div_right _ hd] at hz
      omega
  change 2*K ≤ C.card at hc
  by_cases he : K ≤ E.card
  · exact pick E (filter_subset _ _) he (by
      intro p hp q hq
      exact (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
  · apply pick O (filter_subset _ _) (by omega)
    intro p hp q hq
    have hp' := (mem_filter.mp hp).2
    have hq' := (mem_filter.mp hq).2
    omega

theorem small_gaps (P : Finset ℕ) (X h : ℕ) (hPX : ∀ p ∈ P, p ≤ X)
    (hX : 2^h = X) (hh : 128 ≤ h) (hP : X ≤ 4*h*P.card) :
    ∃ d : ℕ, 0 < d ∧ d ≤ 32*h ∧ ∃ B : Finset ℕ,
      B.card = X/(1024*h^2) ∧ B ⊆ P ∧ (B.image (· + d)) ⊆ P ∧
        Disjoint B (B.image (· + d)) := by
  classical
  let W := 32*h
  let K := X/(1024*h^2)
  have hW : 0 < W := by dsimp [W]; omega
  have hWX : W ≤ X := by
    dsimp [W]
    rw [← hX]
    clear hX hP hPX K W hW
    induction h, hh using Nat.le_induction with
    | base => decide
    | succ h hh ih => rw [pow_succ]; omega
  let D := Finset.Icc 1 W
  let C := fun d : ℕ => P.filter fun p => p+d ∈ P
  let S := P.filter fun p => ∀ d ∈ D, p+d ∉ P
  have near {x y : ℕ} (hx : x ∈ S) (hy : y ∈ S) (hlt : x < y)
      (heq : x/W = y/W) : False := by
    have h1 := Nat.div_add_mod x W
    have h2 := Nat.div_add_mod y W
    have h3 := Nat.mod_lt x hW
    have h4 := Nat.mod_lt y hW
    rw [← heq] at h2
    have hd : y-x ∈ D := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    apply (Finset.mem_filter.mp hx).2 (y-x) hd
    simpa [Nat.add_sub_of_le hlt.le] using (Finset.mem_filter.mp hy).1
  have hS : S.card ≤ X/W+1 := by
    calc
      S.card ≤ (Finset.range (X/W+1)).card := by
        apply Finset.card_le_card_of_injOn (fun x => x/W)
        · intro x hx
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hPX x (mem_filter.mp hx).1)))
        · intro x hx y hy heq
          rcases lt_trichotomy x y with h|h|h
          · exact (near hx hy h heq).elim
          · exact h
          · exact (near hy hx h heq.symm).elim
      _ = _ := Finset.card_range _
  have cover : P ⊆ S ∪ D.biUnion C := by
    intro p hp
    by_cases hnone : ∀ d ∈ D, p+d ∉ P
    · exact mem_union_left _ (mem_filter.mpr ⟨hp,hnone⟩)
    · push Not at hnone
      obtain ⟨d,hd,hpos⟩ := hnone
      exact mem_union_right _ (mem_biUnion.mpr ⟨d,hd,mem_filter.mpr ⟨hp,hpos⟩⟩)
  have hD : D.card = W := by simp [D,Nat.card_Icc]
  suffices hgood : ∃ d ∈ D, 2*K ≤ (C d).card by
    obtain ⟨d,hd,hc⟩ := hgood
    have hd' := mem_Icc.mp hd
    exact ⟨d,hd'.1,hd'.2,separate_pairs P d K hd'.1 hc⟩
  by_contra! hall
  have hcard : P.card ≤ X/W+1+W*(2*K) := calc
    _ ≤ (S ∪ D.biUnion C).card := card_le_card cover
    _ ≤ S.card + (D.biUnion C).card := card_union_le _ _
    _ ≤ (X/W+1) + ∑ d ∈ D, (C d).card := Nat.add_le_add hS (card_biUnion_le ..)
    _ ≤ (X/W+1) + ∑ _d ∈ D, (2*K) := Nat.add_le_add_left (sum_le_sum fun i hi => (hall i hi).le) _
    _ = _ := by simp [hD]
  have hquad : W^2*K ≤ X := by
    dsimp [W,K]
    rw [show (32*h)^2=1024*h^2 by ring, Nat.mul_comm]
    exact Nat.div_mul_le_self _ _
  have hmul := Nat.mul_le_mul_left W hcard
  have hdiv := Nat.div_mul_le_self X W
  have hmass : 8*X ≤ W*P.card := by dsimp [W]; nlinarith
  nlinarith
end A167485

namespace A167485

private lemma scale_exp : ∀ h : ℕ, 128 ≤ h → 262144*h^3 ≤ 2^(h/2) := by
  intro h
  induction h using Nat.strong_induction_on with
  | h h ih =>
    intro hh
    by_cases small : h ≤ 129
    · interval_cases h <;> norm_num
    have hh' : 128 ≤ h-2 := by omega
    have prev := ih (h-2) (by omega) hh'
    have hstep : h=h-2+2 := by omega
    have hexp : h/2=(h-2)/2+1 := by omega
    let k:=h-2
    change 262144*k^3 ≤ 2^((h-2)/2) at prev
    have hlin : h=k+2 := hstep
    have hk : 128 ≤ k := hh'
    have hc : (k+2)^3 ≤ 2*k^3 := by
      nlinarith [Nat.zero_le ((k-8)*k^2), show k-8+8=k by omega,
        Nat.mul_le_mul_right (k^2) (show 8 ≤ k by omega),
        Nat.mul_le_mul_right k (show 128 ≤ k by omega)]
    calc
      262144*h^3 = 262144*(k+2)^3 := by rw [← hlin]
      _ ≤ 262144*(2*k^3) := Nat.mul_le_mul_left _ hc
      _ ≤ 2^((h-2)/2)*2 := by omega
      _ = _ := by rw [hexp, pow_succ 2]

theorem scale_bounds (h d : ℕ) (hh : 128 ≤ h) (_hd : 0<d) (hu : d≤32*h) :
    let X:=2^h
    let K:=X/(1024*h^2)
    let J:=4*2^(h/2)
    let T:=2^(h+h/2)
    0<K ∧ d≤X/(4*h) ∧ 2*K+d + d*(X/d/K+1)*(2*J) ≤ X/(4*h) ∧
      4*X ≤ J^2 ∧ T < (X/(4*h)+1)^2 ∧ 5*X*(2*(h+h/2)) ≤ T ∧ 2*d ≤ X := by
  dsimp only
  let X:=2^h
  let R:=2^(h/2)
  let Z:=1024*h^2
  let K:=X/Z
  change 0<K ∧ d≤X/(4*h) ∧ 2*K+d+d*(X/d/K+1)*(2*(4*R))≤X/(4*h) ∧
    4*X≤(4*R)^2 ∧ 2^(h+h/2)<(X/(4*h)+1)^2 ∧ 5*X*(2*(h+h/2))≤2^(h+h/2) ∧ 2*d≤X
  have hR : 262144*h^3≤R := scale_exp h hh
  have rpos : 0<R := by dsimp [R]; positivity
  have hp : 0<h := by omega
  have sPos : 0<4*h := by omega
  have h2 : 2*(h/2)≤h := by omega
  have h3 : h≤2*(h/2)+1 := by omega
  have rx : R^2≤X := by simpa [R,X,← pow_mul,Nat.mul_comm] using
    (Nat.pow_le_pow_right (by decide : 0<2) h2)
  have xr : X≤2*R^2 := by
    calc
      X ≤ 2^(2*(h/2)+1) := Nat.pow_le_pow_right (by decide) h3
      _ = 2*R^2 := by rw [pow_succ 2]; dsimp [R]; rw [← pow_mul, Nat.mul_comm 2 (h/2)]; ring
  have hlow : h≤h^2 := by nlinarith [Nat.mul_le_mul_left h hp]
  have hcub : h^2≤h^3 := by nlinarith [Nat.mul_le_mul_left (h^2) hp]
  have rle : R≤R^2 := by nlinarith [Nat.mul_le_mul_left R rpos]
  have hz : 0<Z := by dsimp [Z]; positivity
  have hZ : Z≤X := by dsimp [Z]; omega
  have hK : 0<K := Nat.div_pos hZ hz
  have hden := Nat.div_mul_le_self X Z
  change K*Z≤X at hden
  have large := Nat.lt_mul_div_succ X hz
  change X<Z*(K+1) at large
  have hcap : X ≤ K*(2*Z) := by nlinarith [Nat.mul_le_mul_left Z hK]
  have a1 := Nat.div_mul_le_self (X/d) K
  have a2 := Nat.div_mul_le_self X d
  have aq : d*(X/d/K)*K ≤ X := by
    calc
      _ = ((X/d/K)*K)*d := by ring
      _ ≤ (X/d)*d := Nat.mul_le_mul_right d a1
      _ ≤ _ := a2
  have hbins : d*(X/d/K+1) ≤ 2080*h^2 := by
    have hhq : d*(X/d/K) ≤ 2*Z := by
      exact Nat.le_of_mul_le_mul_right (aq.trans (by simpa [Nat.mul_comm K (2*Z)] using hcap)) hK
    dsimp [Z] at hhq
    nlinarith
  have hroot : 4*h*(4*h*R) ≤ X := by
    calc
      _ = (16*h^2)*R := by ring
      _ ≤ R*R := Nat.mul_le_mul_right R (by omega)
      _ = R^2 := by ring
      _ ≤ _ := rx
  have htop : 2^(h+h/2)=X*R := pow_add ..
  have hkpart : 2*K*(8*h) ≤ X := by
    calc
      _ = K*(16*h) := by ring
      _ ≤ K*Z := Nat.mul_le_mul_left K (by dsimp [Z]; omega)
      _ ≤ _ := hden
  have hdp : d≤32*h^2*R := by
    have : 32*h^2 ≤ 32*h^2*R := by nlinarith [Nat.mul_le_mul_left (32*h^2) rpos]
    omega
  have hbpart : (d+d*(X/d/K+1)*(2*(4*R)))*(8*h)≤X := by
    calc
      _ ≤ (32*h^2*R+2080*h^2*(2*(4*R)))*(8*h) := by gcongr
      _ = (133376*h^3)*R := by ring
      _ ≤ R*R := Nat.mul_le_mul_right R (by omega)
      _ = R^2 := by ring
      _ ≤ _ := rx
  have hwhole : 2*K+d+d*(X/d/K+1)*(2*(4*R))≤X/(4*h) := by
    apply (Nat.le_div_iff_mul_le sPos).mpr
    nlinarith
  refine ⟨hK,by omega,hwhole,by nlinarith,?_,?_,by omega⟩
  · rw [htop]
    have hcompare : 4*h*R ≤ X/(4*h) := by
      apply (Nat.le_div_iff_mul_le sPos).mpr
      rwa [Nat.mul_comm]
    have upper := Nat.lt_mul_div_succ X sPos
    calc
      _ < ((4*h)*(X/(4*h)+1))*R := Nat.mul_lt_mul_of_pos_right upper rpos
      _ = (X/(4*h)+1)*(4*h*R) := by ring
      _ ≤ (X/(4*h)+1)*(X/(4*h)+1) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  · rw [htop]
    calc
      _ = X*(10*(h+h/2)) := by ring
      _ ≤ X*R := Nat.mul_le_mul_left _ (by omega)
end A167485

namespace A167485

open Finset

theorem subset_sum_insert_add {P : Finset ℕ} {p n : ℕ} (hp : p ∉ P) (h : n ∈ P.subsetSum) :
    p+n ∈ (insert p P).subsetSum := by
  obtain ⟨A,hA,rfl⟩ := mem_subsetSum_iff.mp h
  exact mem_subsetSum_iff.mpr ⟨insert p A, insert_subset_insert _ hA,
    sum_insert (fun h => hp (hA h))⟩

theorem extend_primes (P : Finset ℕ) (u T a w : ℕ) (hu : 2 ≤ u) (hw : 2*u ≤ w)
    (hP : ∀ p ∈ P, p ≤ u) (hseed : ∀ n, a ≤ n → n ≤ a+w → n ∈ P.subsetSum) :
    ∀ n, a ≤ n → n ≤ a + w + ∑ q ∈ (Finset.Ioc u T).filter Nat.Prime, q →
      n ∈ (P ∪ (Finset.Ioc u T).filter Nat.Prime).subsetSum := by
  let Q (t : ℕ) := (Ioc u t).filter Nat.Prime
  suffices hall : ∀ t : ℕ,
      (∀ p ∈ Q t, 2*p ≤ w + ∑ q ∈ Q t, q) ∧
      (∀ n, a ≤ n → n ≤ a+w+∑ q ∈ Q t, q → n ∈ (P ∪ Q t).subsetSum) from (hall T).2
  intro t
  induction t with
  | zero => simpa [Q] using hseed
  | succ t ih =>
    by_cases h : u < t+1 ∧ Nat.Prime (t+1)
    · have hnew : t+1 ∉ Q t := by simp [Q]
      have hnew' : t+1 ∉ P ∪ Q t := by
        simpa [hnew] using (fun hp => (h.1.not_ge <| hP _ hp) : t+1 ∉ P)
      have heq : Q (t+1) = insert (t+1) (Q t) := by
        ext p
        simp only [Q, mem_filter, mem_Ioc, mem_insert]
        constructor
        · rintro ⟨⟨h1,h2⟩,h3⟩
          by_cases he : p=t+1
          · exact Or.inl he
          · exact Or.inr ⟨⟨h1,by omega⟩, h3⟩
        · rintro (rfl | ⟨⟨h1,h2⟩,h3⟩)
          · exact ⟨⟨h.1,by omega⟩,h.2⟩
          · exact ⟨⟨h1,by omega⟩,h3⟩
      have hwidth : t+1 ≤ w + ∑ q ∈ Q t, q := by
        obtain ⟨p, hp, hl, hr⟩ := Nat.exists_prime_lt_and_le_two_mul ((t+1)/2) (by omega)
        have hodd := h.2.eq_two_or_odd
        have hpt : p ≤ t := by omega
        by_cases hpu : u < p
        · have hi := ih.1 p (show p ∈ Q t by exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpu,hpt⟩,hp⟩)
          omega
        · omega
      rw [heq, sum_insert hnew, union_insert]
      constructor
      · intro p hp
        rcases mem_insert.mp hp with rfl | hp
        · omega
        · have := ih.1 p hp
          omega
      · intro n hn hupper
        by_cases hold : n ≤ a+w+∑ q ∈ Q t, q
        · exact subsetSum_mono (subset_insert _ _) (ih.2 n hn hold)
        · have old := ih.2 (n-(t+1)) (by omega) (by omega)
          have hsum := subset_sum_insert_add hnew' old
          rwa [show t+1+(n-(t+1))=n by omega] at hsum
    · have heq : Q (t+1) = Q t := by
        ext p
        simp only [Q, mem_filter, mem_Ioc]
        by_cases he : p=t+1
        · subst p; tauto
        · constructor <;> rintro ⟨⟨h1,h2⟩,h3⟩ <;> exact ⟨⟨h1,by omega⟩,h3⟩
      rwa [heq]

end A167485

namespace A167485

open Finset

theorem dyadic_scale (h n : ℕ) (hh : 128 ≤ h) (hlo : (2^h)^2 ≤ n) (hhi : n ≤ 4*(2^h)^2) :
    ∃ b T : ℕ, ∃ P : Finset ℕ,
      T < b^2 ∧ (∀ p ∈ P, p.Prime ∧ b ≤ p ∧ p ≤ T) ∧ n ∈ P.subsetSum := by
  classical
  let X := 2^h
  let K := X/(1024*h^2)
  let J := 4*2^(h/2)
  let T := 2^(h+h/2)
  let m := X/(4*h)
  let P := (Ioc m X).filter Nat.Prime
  let Q := (Ioc X T).filter Nat.Prime
  have hpinfo (p : ℕ) (hp : p ∈ P) : m < p ∧ p ≤ X ∧ p.Prime := by
    simpa [P, and_assoc] using hp
  have pbound : ∀ p ∈ P, p ≤ X := fun p hp => (hpinfo p hp).2.1
  have hpc : X ≤ 4*h*P.card := prime_window_lower (by omega : 3 ≤ h)
  have hm : m ≤ P.card := calc
    _ ≤ (4*h*P.card)/(4*h) := Nat.div_le_div_right hpc
    _ = _ := Nat.mul_div_cancel_left _ (by omega)
  obtain ⟨d,hd,hu,B,hB,lower,upper,cross⟩ := small_gaps P X h pbound rfl hh hpc
  obtain ⟨hk,hdm,hcap,hJ,hT,hprimes,_⟩ := scale_bounds h d hh hd hu
  change 2*K+d+d*(X/d/K+1)*(2*J) ≤ m at hcap
  have hfac : 1 ≤ d*(X/d/K+1) := Nat.mul_pos hd (Nat.succ_pos _)
  have hJcap : 2*J ≤ d*(X/d/K+1)*(2*J) := Nat.le_mul_of_pos_left _ hfac
  have hbudget : K+J+d ≤ X := by have := Nat.div_le_self X (4*h); change m≤X at this; omega
  have hunit (p : ℕ) (hp : p ∈ P) : p.Coprime d := by
    apply (hpinfo p hp).2.2.coprime_iff_not_dvd.mpr
    intro hpd
    have := Nat.le_of_dvd hd hpd
    have := (hpinfo p hp).1
    omega
  obtain ⟨a,ha,hseed⟩ := interval_seed P B X d K J hd hk hJ pbound hunit hB lower upper cross
    (hcap.trans hm) hbudget
  have ht : 3 ≤ h+h/2 := by omega
  have htail : 4*X^2 ≤ ∑ p ∈ Q, p := prime_tail_lower ht hprimes
  have hXT : X ≤ T := Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..)
  have hmX : m ≤ X := Nat.div_le_self ..
  refine ⟨m+1,T,P∪Q,hT,?_,?_⟩
  · intro p hp
    rcases mem_union.mp hp with hp | hp
    · obtain ⟨hpm,hpx,hpr⟩ := hpinfo p hp
      exact ⟨hpr,hpm,hpx.trans hXT⟩
    · obtain ⟨hp',hpr⟩ := mem_filter.mp hp
      obtain ⟨hxp,hpt⟩ := mem_Ioc.mp hp'
      exact ⟨hpr,hmX.trans_lt hxp,hpt⟩
  · apply extend_primes P X T a (2*X) (by change 2^1 ≤ 2^h; exact Nat.pow_le_pow_right (by decide) (by omega)) (le_refl _) pbound hseed
    · exact ha.trans hlo
    · change n ≤ a+2*X+ ∑ p ∈ Q, p
      exact (hhi.trans htail).trans (Nat.le_add_left ..)

end A167485

namespace A167485
open Finset

abbrev PrimePairs := List (ℕ × ℕ)

def pairEntries : PrimePairs → List ℕ
  | [] => []
  | (p,q)::xs => p::q::pairEntries xs

def pairOffset (xs : PrimePairs) := (xs.map Prod.fst).sum
def pairWidth (xs : PrimePairs) := (xs.map fun (p,q) => (q-p)/2).sum

def pairCheck : PrimePairs → Bool
  | [] => true
  | (p,q)::xs => decide (q = p+2*((q-p)/2) ∧ (q-p)/2 ≤ pairWidth xs+1) && pairCheck xs

private lemma seed_choices (xs : PrimePairs) (hd : (pairEntries xs).Nodup) (hc : pairCheck xs = true)
    (i : ℕ) (hi : i ≤ pairWidth xs) :
    pairOffset xs+2*i ∈ (pairEntries xs).toFinset.subsetSum := by
  induction xs generalizing i with
  | nil => simp [pairWidth] at hi; simp [pairOffset,pairEntries,hi]
  | cons f xs ih =>
    rcases f with ⟨p,q⟩
    change (p::q::pairEntries xs).Nodup at hd
    obtain ⟨hp,hq'⟩ := List.nodup_cons.mp hd
    obtain ⟨hq,_⟩ := List.nodup_cons.mp hq'
    obtain ⟨hpair,hxs⟩ := Bool.and_eq_true_iff.mp hc
    obtain ⟨heq,hstep⟩ := of_decide_eq_true hpair
    let step := (q-p)/2
    change step + pairWidth xs ≥ i at hi
    change p+pairOffset xs+2*i ∈ (p::q::pairEntries xs).toFinset.subsetSum
    rw [List.toFinset_cons,List.toFinset_cons]
    have hp' : p ∉ insert q (pairEntries xs).toFinset := by simpa using hp
    have hq' : q ∉ (pairEntries xs).toFinset := by simpa using hq
    have hnd : (pairEntries xs).Nodup := (List.nodup_cons.mp (List.nodup_cons.mp hd).2).2
    by_cases h : i ≤ pairWidth xs
    · have hh := subset_sum_insert_add hp'
        (subsetSum_mono (subset_insert q _) (ih hnd hxs i h))
      simpa [Nat.add_assoc] using hh
    · have hi' : i-step ≤ pairWidth xs := by omega
      have hh := subsetSum_mono (subset_insert p _) (subset_sum_insert_add hq' (ih hnd hxs _ hi'))
      have : p+pairOffset xs+2*i = q+(pairOffset xs+2*(i-step)) := by dsimp [step] at *;omega
      rwa [this]

structure SeedStage where
  exponent : ℕ
  extra : ℕ
  pairs : PrimePairs

def SeedStage.base (s : SeedStage) := 2^s.exponent
def SeedStage.level (s : SeedStage) := 2*s.exponent-1
def SeedStage.top (s : SeedStage) := 2^s.level
def SeedStage.threshold (s : SeedStage) := s.top/(4*s.level)
def SeedStage.entries (s : SeedStage) := s.extra :: pairEntries s.pairs
def SeedStage.lo (s : SeedStage) := pairOffset s.pairs+s.extra+1
def SeedStage.hi (s : SeedStage) := s.threshold^2+1

def SeedStage.valid (s : SeedStage) : Bool := decide (
  2 ≤ s.base ∧ 3 ≤ s.level ∧ s.top < s.base^2 ∧ 2*s.base < s.threshold ∧
  2*s.base ≤ s.top ∧ s.entries.Nodup ∧ s.extra%2 = 1 ∧ 2*pairWidth s.pairs ≥ s.extra+4*s.base)
  && pairCheck s.pairs && s.entries.all (fun p => decide (s.base ≤ p ∧ p ≤ 2*s.base))

private theorem abundant_upper_primes (s : SeedStage) (hl : 3 ≤ s.level) (hu : 2*s.base < s.threshold) :
    s.threshold^2 ≤ ∑ q ∈ (Ioc (2*s.base) s.top).filter Nat.Prime, q := by
  let U := s.threshold
  let T := s.top
  let R := (Ioc U T).filter Nat.Prime
  let L := (range U).filter fun i => (i+1).Prime
  have hpi := pi_dyadic s.level hl
  change T ≤ 2*s.level*Nat.primeCounting T at hpi
  have hmul : 4*s.level*U ≤ T := Nat.mul_div_le T (4*s.level)
  have hlpos : 0 < 2*s.level := by omega
  have htw : 2*U ≤ Nat.primeCounting T := by
    apply Nat.le_of_mul_le_mul_left (c:=2*s.level) _ hlpos
    nlinarith only [hpi,hmul]
  have hcard : Nat.primeCounting T ≤ U+R.card := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    have sub : T.primesLE ⊆ Icc 1 U ∪ R := by
      intro p hp
      obtain ⟨hle,hp⟩ := Nat.mem_primesLE.mp hp
      by_cases hh : p ≤ U
      · exact mem_union_left _ (mem_Icc.mpr ⟨hp.one_le,hh⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,hle⟩,hp⟩)
    exact (card_le_card sub).trans (by simpa using card_union_le (Icc 1 U) R)
  have hR : U ≤ R.card := by omega
  have hsum : U*R.card ≤ ∑ p ∈ R,p := by
    calc
      U*R.card = ∑ _ ∈ R, U := by simp [mul_comm]
      _ ≤ _ := sum_le_sum fun p hp => (mem_Ioc.mp (mem_filter.mp hp).1).1.le
  have hsub : R ⊆ (Ioc (2*s.base) T).filter Nat.Prime := by
    intro p hp
    obtain ⟨hi,hp⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hu.trans (mem_Ioc.mp hi).1,(mem_Ioc.mp hi).2⟩,hp⟩
  exact (show U^2 ≤ U*R.card by simpa [pow_two] using Nat.mul_le_mul_left U hR).trans
    (hsum.trans (sum_le_sum_of_subset_of_nonneg hsub (by simp)))

/-- A prime subset whose sum, after adding one, is an initial divisor sum. -/
def PrimeSupported (n : ℕ) : Prop := ∃ b T : ℕ, ∃ P : Finset ℕ,
  T < b^2 ∧ (∀ p ∈ P, p.Prime ∧ b ≤ p ∧ p ≤ T) ∧ n-1 ∈ P.subsetSum

theorem seed_stage_covers (s : SeedStage) (valid : s.valid = true) (prime : ∀ p ∈ s.entries, p.Prime)
    (n : ℕ) (hn : s.lo ≤ n) (hhi : n ≤ s.hi) : PrimeSupported n := by
  obtain ⟨left,hbounds⟩ := Bool.and_eq_true_iff.mp valid
  obtain ⟨hdata,hpair⟩ := Bool.and_eq_true_iff.mp left
  obtain ⟨hb,hl,ht,hu,hbt,hnd,ho,hw⟩ := of_decide_eq_true hdata
  let P := s.entries.toFinset
  let W := 2*pairWidth s.pairs-s.extra
  let A := pairOffset s.pairs+s.extra
  have bounds (p : ℕ) (hp : p ∈ P) : s.base ≤ p ∧ p ≤ 2*s.base := by
    exact of_decide_eq_true (List.all_eq_true.mp hbounds p (List.mem_toFinset.mp hp))
  have hW : 2*(2*s.base) ≤ W := by dsimp [W];omega
  have hseed (k : ℕ) (hlo : A ≤ k) (hhi : k ≤ A+W) : k ∈ P.subsetSum := by
    have hnr := (List.nodup_cons.mp hnd).1
    have hnd' := (List.nodup_cons.mp hnd).2
    have hfull : P = insert s.extra (pairEntries s.pairs).toFinset := List.toFinset_cons ..
    rw [hfull]
    dsimp [A,W] at hlo hhi
    let a := pairOffset s.pairs
    by_cases h : (k-a)%2=0
    · have hsize : (k-a)/2 ≤ pairWidth s.pairs := by dsimp [a] at *;omega
      have hh := subsetSum_mono (subset_insert s.extra _) (seed_choices _ hnd' hpair _ hsize)
      rwa [show pairOffset s.pairs+2*((k-a)/2)=k by dsimp [a] at *;omega] at hh
    · have hsize : (k-a-s.extra)/2 ≤ pairWidth s.pairs := by dsimp [a] at *;omega
      have hh := subset_sum_insert_add (p:=s.extra) (by simpa using hnr) (seed_choices _ hnd' hpair _ hsize)
      rwa [show s.extra+(pairOffset s.pairs+2*((k-a-s.extra)/2))=k by dsimp [a] at *;omega] at hh
  let Q := (Ioc (2*s.base) s.top).filter Nat.Prime
  have hq := abundant_upper_primes s hl hu
  have sum := extend_primes P (2*s.base) s.top A W (by omega) hW (fun p hp => (bounds p hp).2) hseed (n-1)
  refine ⟨s.base,s.top,P ∪ Q,ht,?_,sum (by change A+1 ≤ n at hn;omega) ?_⟩
  · intro p hp
    rcases mem_union.mp hp with h|h
    · exact ⟨prime _ (List.mem_toFinset.mp h),(bounds p h).1,(bounds p h).2.trans hbt⟩
    · obtain ⟨h',hp'⟩ := mem_filter.mp h
      have h' := mem_Ioc.mp h'
      exact ⟨hp',by omega,h'.2⟩
  · change n ≤ s.threshold^2+1 at hhi
    omega

end A167485

namespace A167485

/-- Binary modular powering with explicit recursion depth. -/
def modPower (a n e : ℕ) : ℕ → ℕ
  | 0 => 1
  | fuel+1 =>
    if e = 0 then 1 else
      let x := modPower a n (e/2) fuel
      (x*x*(if e%2=0 then 1 else a)) % n

lemma modPower_cast (a n e fuel : ℕ) (he : e < 2^fuel) :
    (modPower a n e fuel : ZMod n) = (a : ZMod n)^e := by
  induction fuel generalizing e with
  | zero =>
    have : e=0 := by simp at he;omega
    simp [modPower,this]
  | succ k ih =>
    rw [modPower]
    split
    · rename_i hz; simp [hz]
    have hdiv : e/2 < 2^k := by rw [pow_succ] at he; omega
    rw [ZMod.natCast_mod,Nat.cast_mul,Nat.cast_mul,ih _ hdiv]
    split
    · rename_i hp
      rw [Nat.cast_one,mul_one,←pow_add]
      congr 1;omega
    · rename_i hp
      rw [←pow_add,←pow_succ]
      congr 1;omega

private def factorProduct (factors : List (ℕ × ℕ)) :=
  (factors.map (fun (q,e) => q^e)).prod

private lemma prime_factor_mem (L : List (ℕ × ℕ)) {q : ℕ} (hq : q.Prime)
    (hprime : ∀ f ∈ L, f.1.Prime) (hdiv : q ∣ factorProduct L) :
    ∃ f ∈ L, f.1=q := by
  induction L with
  | nil =>
    simp [factorProduct] at hdiv
    exact (hq.ne_one hdiv).elim
  | cons f fs ih =>
    change q ∣ f.1^f.2 * factorProduct fs at hdiv
    rcases hq.dvd_mul.mp hdiv with hd | ht
    · have h := (Nat.prime_dvd_prime_iff_eq hq (hprime _ (by simp))).mp (hq.dvd_of_dvd_pow hd)
      exact ⟨f,by simp,h.symm⟩
    · obtain ⟨g,hg,he⟩ := ih (fun f hf => hprime f (by simp [hf])) ht
      exact ⟨g,by simp [hg],he⟩

def rowOK (p a : ℕ) (fs : List (ℕ × ℕ)) : Bool :=
  decide (1 < p ∧ p < 2^80 ∧ factorProduct fs = p-1 ∧ modPower a p (p-1) 80 % p = 1) &&
    fs.all fun f => decide (modPower a p ((p-1)/f.1) 80 % p ≠ 1)

theorem row_sound {p a : ℕ} {fs : List (ℕ × ℕ)}
    (h : List.Forall (fun f : ℕ × ℕ => f.1.Prime) fs)
    (hc : rowOK p a fs = true) : p.Prime := by
  obtain ⟨hb, hf⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hp,hlim,hprod,hpow⟩ := of_decide_eq_true hb
  apply lucas_primality p (a:ZMod p)
  · calc
      (a:ZMod p)^(p-1) = (modPower a p (p-1) 80 : ℕ) := (modPower_cast a p (p-1) 80 (by omega)).symm
      _ = ((1:ℕ):ZMod p) := (ZMod.natCast_eq_natCast_iff' _ 1 p).mpr
        (by simpa only [Nat.mod_eq_of_lt hp] using hpow)
      _ = 1 := Nat.cast_one
  · intro q hq hd he
    obtain ⟨f, hmem, hfq⟩ := prime_factor_mem fs hq (List.forall_iff_forall_mem.mp h) (hprod.symm ▸ hd)
    have hne := of_decide_eq_true (List.all_eq_true.mp hf f hmem)
    rw [hfq] at hne
    have hcast : ((modPower a p ((p-1)/q) 80 : ℕ):ZMod p) = ((1:ℕ):ZMod p) := calc
      _ = (a:ZMod p)^((p-1)/q) := modPower_cast a p ((p-1)/q) 80 ((Nat.div_le_self ..).trans_lt (by omega))
      _ = 1 := he
      _ = _ := Nat.cast_one.symm
    apply hne
    simpa [Nat.mod_eq_of_lt hp] using (ZMod.natCast_eq_natCast_iff' _ 1 p).mp hcast

end A167485

namespace A167485

/-- Primality certificates for the separate inputs of the Lucas tests. -/
private theorem prime_2 : Nat.Prime 2 := by norm_num1
private theorem prime_3 : Nat.Prime 3 := by norm_num1
private theorem prime_5 : Nat.Prime 5 := by norm_num1
private theorem prime_7 : Nat.Prime 7 := by norm_num1
private theorem prime_11 : Nat.Prime 11 := by norm_num1
private theorem prime_13 : Nat.Prime 13 := by norm_num1
private theorem prime_17 : Nat.Prime 17 := by norm_num1
private theorem prime_19 : Nat.Prime 19 := by norm_num1
private theorem prime_23 : Nat.Prime 23 := by norm_num1
private theorem prime_29 : Nat.Prime 29 := by norm_num1
private theorem prime_31 : Nat.Prime 31 := by norm_num1
private theorem prime_37 : Nat.Prime 37 := by norm_num1
private theorem prime_41 : Nat.Prime 41 := by norm_num1
private theorem prime_43 : Nat.Prime 43 := by norm_num1
private theorem prime_47 : Nat.Prime 47 := by norm_num1
private theorem prime_53 : Nat.Prime 53 := by norm_num1
private theorem prime_59 : Nat.Prime 59 := by norm_num1
private theorem prime_61 : Nat.Prime 61 := by norm_num1
private theorem prime_67 : Nat.Prime 67 := by norm_num1
private theorem prime_71 : Nat.Prime 71 := by norm_num1
private theorem prime_73 : Nat.Prime 73 := by norm_num1
private theorem prime_79 : Nat.Prime 79 := by norm_num1
private theorem prime_83 : Nat.Prime 83 := by norm_num1
private theorem prime_89 : Nat.Prime 89 := by norm_num1
private theorem prime_97 : Nat.Prime 97 := by norm_num1
private theorem prime_101 : Nat.Prime 101 := by norm_num1
private theorem prime_103 : Nat.Prime 103 := by norm_num1
private theorem prime_107 : Nat.Prime 107 := by norm_num1
private theorem prime_109 : Nat.Prime 109 := by norm_num1
private theorem prime_113 : Nat.Prime 113 := by norm_num1
private theorem prime_127 : Nat.Prime 127 := by norm_num1
private theorem prime_131 : Nat.Prime 131 := by norm_num1
private theorem prime_137 : Nat.Prime 137 := by norm_num1
private theorem prime_139 : Nat.Prime 139 := by norm_num1
private theorem prime_149 : Nat.Prime 149 := by norm_num1
private theorem prime_151 : Nat.Prime 151 := by norm_num1
private theorem prime_157 : Nat.Prime 157 := by norm_num1
private theorem prime_163 : Nat.Prime 163 := by norm_num1
private theorem prime_167 : Nat.Prime 167 := by norm_num1
private theorem prime_173 : Nat.Prime 173 := by norm_num1
private theorem prime_179 : Nat.Prime 179 := by norm_num1
private theorem prime_181 : Nat.Prime 181 := by norm_num1
private theorem prime_191 : Nat.Prime 191 := by norm_num1
private theorem prime_193 : Nat.Prime 193 := by norm_num1
private theorem prime_197 : Nat.Prime 197 := by norm_num1
private theorem prime_199 : Nat.Prime 199 := by norm_num1
private theorem prime_211 : Nat.Prime 211 := by norm_num1
private theorem prime_223 : Nat.Prime 223 := by norm_num1
private theorem prime_227 : Nat.Prime 227 := by norm_num1
private theorem prime_229 : Nat.Prime 229 := by norm_num1
private theorem prime_233 : Nat.Prime 233 := by norm_num1
private theorem prime_239 : Nat.Prime 239 := by norm_num1
private theorem prime_241 : Nat.Prime 241 := by norm_num1
private theorem prime_251 : Nat.Prime 251 := by norm_num1
private theorem prime_257 : Nat.Prime 257 := by norm_num1
private theorem prime_263 : Nat.Prime 263 := by norm_num1
private theorem prime_269 : Nat.Prime 269 := by norm_num1
private theorem prime_271 : Nat.Prime 271 := by norm_num1
private theorem prime_277 : Nat.Prime 277 := by norm_num1
private theorem prime_281 : Nat.Prime 281 := by norm_num1
private theorem prime_283 : Nat.Prime 283 := by norm_num1
private theorem prime_293 : Nat.Prime 293 := by norm_num1
private theorem prime_307 : Nat.Prime 307 := by norm_num1
private theorem prime_311 : Nat.Prime 311 := by norm_num1
private theorem prime_313 : Nat.Prime 313 := by norm_num1
private theorem prime_317 : Nat.Prime 317 := by norm_num1
private theorem prime_331 : Nat.Prime 331 := by norm_num1
private theorem prime_337 : Nat.Prime 337 := by norm_num1
private theorem prime_347 : Nat.Prime 347 := by norm_num1
private theorem prime_349 : Nat.Prime 349 := by norm_num1
private theorem prime_353 : Nat.Prime 353 := by norm_num1
private theorem prime_359 : Nat.Prime 359 := by norm_num1
private theorem prime_367 : Nat.Prime 367 := by norm_num1
private theorem prime_373 : Nat.Prime 373 := by norm_num1
private theorem prime_379 : Nat.Prime 379 := by norm_num1
private theorem prime_383 : Nat.Prime 383 := by norm_num1
private theorem prime_389 : Nat.Prime 389 := by norm_num1
private theorem prime_397 : Nat.Prime 397 := by norm_num1
private theorem prime_401 : Nat.Prime 401 := by norm_num1
private theorem prime_409 : Nat.Prime 409 := by norm_num1
private theorem prime_419 : Nat.Prime 419 := by norm_num1
private theorem prime_421 : Nat.Prime 421 := by norm_num1
private theorem prime_431 : Nat.Prime 431 := by norm_num1
private theorem prime_433 : Nat.Prime 433 := by norm_num1
private theorem prime_439 : Nat.Prime 439 := by norm_num1
private theorem prime_443 : Nat.Prime 443 := by norm_num1
private theorem prime_449 : Nat.Prime 449 := by norm_num1
private theorem prime_457 : Nat.Prime 457 := by norm_num1
private theorem prime_461 : Nat.Prime 461 := by norm_num1
private theorem prime_463 : Nat.Prime 463 := by norm_num1
private theorem prime_467 : Nat.Prime 467 := by norm_num1
private theorem prime_487 : Nat.Prime 487 := by norm_num1
private theorem prime_491 : Nat.Prime 491 := by norm_num1
private theorem prime_499 : Nat.Prime 499 := by norm_num1
private theorem prime_503 : Nat.Prime 503 := by norm_num1
private theorem prime_521 : Nat.Prime 521 := by norm_num1
private theorem prime_523 : Nat.Prime 523 := by norm_num1
private theorem prime_541 : Nat.Prime 541 := by norm_num1
private theorem prime_547 : Nat.Prime 547 := by norm_num1
private theorem prime_557 : Nat.Prime 557 := by norm_num1
private theorem prime_563 : Nat.Prime 563 := by norm_num1
private theorem prime_569 : Nat.Prime 569 := by norm_num1
private theorem prime_571 : Nat.Prime 571 := by norm_num1
private theorem prime_577 : Nat.Prime 577 := by norm_num1
private theorem prime_587 : Nat.Prime 587 := by norm_num1
private theorem prime_593 : Nat.Prime 593 := by norm_num1
private theorem prime_599 : Nat.Prime 599 := by norm_num1
private theorem prime_601 : Nat.Prime 601 := by norm_num1
private theorem prime_607 : Nat.Prime 607 := by norm_num1
private theorem prime_613 : Nat.Prime 613 := by norm_num1
private theorem prime_617 : Nat.Prime 617 := by norm_num1
private theorem prime_619 : Nat.Prime 619 := by norm_num1
private theorem prime_631 : Nat.Prime 631 := by norm_num1
private theorem prime_641 : Nat.Prime 641 := by norm_num1
private theorem prime_643 : Nat.Prime 643 := by norm_num1
private theorem prime_647 : Nat.Prime 647 := by norm_num1
private theorem prime_653 : Nat.Prime 653 := by norm_num1
private theorem prime_659 : Nat.Prime 659 := by norm_num1
private theorem prime_661 : Nat.Prime 661 := by norm_num1
private theorem prime_673 : Nat.Prime 673 := by norm_num1
private theorem prime_677 : Nat.Prime 677 := by norm_num1
private theorem prime_683 : Nat.Prime 683 := by norm_num1
private theorem prime_701 : Nat.Prime 701 := by norm_num1
private theorem prime_709 : Nat.Prime 709 := by norm_num1
private theorem prime_719 : Nat.Prime 719 := by norm_num1
private theorem prime_727 : Nat.Prime 727 := by norm_num1
private theorem prime_733 : Nat.Prime 733 := by norm_num1
private theorem prime_739 : Nat.Prime 739 := by norm_num1
private theorem prime_751 : Nat.Prime 751 := by norm_num1
private theorem prime_757 : Nat.Prime 757 := by norm_num1
private theorem prime_761 : Nat.Prime 761 := by norm_num1
private theorem prime_769 : Nat.Prime 769 := by norm_num1
private theorem prime_797 : Nat.Prime 797 := by norm_num1
private theorem prime_821 : Nat.Prime 821 := by norm_num1
private theorem prime_823 : Nat.Prime 823 := by norm_num1
private theorem prime_829 : Nat.Prime 829 := by norm_num1
private theorem prime_857 : Nat.Prime 857 := by norm_num1
private theorem prime_859 : Nat.Prime 859 := by norm_num1
private theorem prime_863 : Nat.Prime 863 := by norm_num1
private theorem prime_877 : Nat.Prime 877 := by norm_num1
private theorem prime_883 : Nat.Prime 883 := by norm_num1
private theorem prime_907 : Nat.Prime 907 := by norm_num1
private theorem prime_919 : Nat.Prime 919 := by norm_num1
private theorem prime_929 : Nat.Prime 929 := by norm_num1
private theorem prime_941 : Nat.Prime 941 := by norm_num1
private theorem prime_953 : Nat.Prime 953 := by norm_num1
private theorem prime_967 : Nat.Prime 967 := by norm_num1
private theorem prime_971 : Nat.Prime 971 := by norm_num1
private theorem prime_977 : Nat.Prime 977 := by norm_num1
private theorem prime_983 : Nat.Prime 983 := by norm_num1
private theorem prime_991 : Nat.Prime 991 := by norm_num1
private theorem prime_997 : Nat.Prime 997 := by norm_num1
private theorem prime_1009 : Nat.Prime 1009 := by norm_num1
private theorem prime_1013 : Nat.Prime 1013 := by norm_num1
private theorem prime_1019 : Nat.Prime 1019 := by norm_num1
private theorem prime_1021 : Nat.Prime 1021 := by norm_num1
private theorem prime_1031 : Nat.Prime 1031 := by norm_num1
private theorem prime_1039 : Nat.Prime 1039 := by norm_num1
private theorem prime_1049 : Nat.Prime 1049 := by norm_num1
private theorem prime_1051 : Nat.Prime 1051 := by norm_num1
private theorem prime_1061 : Nat.Prime 1061 := by norm_num1
private theorem prime_1063 : Nat.Prime 1063 := by norm_num1
private theorem prime_1069 : Nat.Prime 1069 := by norm_num1
private theorem prime_1087 : Nat.Prime 1087 := by norm_num1
private theorem prime_1093 : Nat.Prime 1093 := by norm_num1
private theorem prime_1109 : Nat.Prime 1109 := by norm_num1
private theorem prime_1123 : Nat.Prime 1123 := by norm_num1
private theorem prime_1129 : Nat.Prime 1129 := by norm_num1
private theorem prime_1151 : Nat.Prime 1151 := by norm_num1
private theorem prime_1171 : Nat.Prime 1171 := by norm_num1
private theorem prime_1187 : Nat.Prime 1187 := by norm_num1
private theorem prime_1193 : Nat.Prime 1193 := by norm_num1
private theorem prime_1229 : Nat.Prime 1229 := by norm_num1
private theorem prime_1249 : Nat.Prime 1249 := by norm_num1
private theorem prime_1279 : Nat.Prime 1279 := by norm_num1
private theorem prime_1283 : Nat.Prime 1283 := by norm_num1
private theorem prime_1297 : Nat.Prime 1297 := by norm_num1
private theorem prime_1319 : Nat.Prime 1319 := by norm_num1
private theorem prime_1327 : Nat.Prime 1327 := by norm_num1
private theorem prime_1367 : Nat.Prime 1367 := by norm_num1
private theorem prime_1409 : Nat.Prime 1409 := by norm_num1
private theorem prime_1429 : Nat.Prime 1429 := by norm_num1
private theorem prime_1453 : Nat.Prime 1453 := by norm_num1
private theorem prime_1471 : Nat.Prime 1471 := by norm_num1
private theorem prime_1483 : Nat.Prime 1483 := by norm_num1
private theorem prime_1489 : Nat.Prime 1489 := by norm_num1
private theorem prime_1493 : Nat.Prime 1493 := by norm_num1
private theorem prime_1499 : Nat.Prime 1499 := by norm_num1
private theorem prime_1511 : Nat.Prime 1511 := by norm_num1
private theorem prime_1543 : Nat.Prime 1543 := by norm_num1
private theorem prime_1571 : Nat.Prime 1571 := by norm_num1
private theorem prime_1597 : Nat.Prime 1597 := by norm_num1
private theorem prime_1607 : Nat.Prime 1607 := by norm_num1
private theorem prime_1613 : Nat.Prime 1613 := by norm_num1
private theorem prime_1619 : Nat.Prime 1619 := by norm_num1
private theorem prime_1657 : Nat.Prime 1657 := by norm_num1
private theorem prime_1667 : Nat.Prime 1667 := by norm_num1
private theorem prime_1693 : Nat.Prime 1693 := by norm_num1
private theorem prime_1709 : Nat.Prime 1709 := by norm_num1
private theorem prime_1721 : Nat.Prime 1721 := by norm_num1
private theorem prime_1733 : Nat.Prime 1733 := by norm_num1
private theorem prime_1777 : Nat.Prime 1777 := by norm_num1
private theorem prime_1789 : Nat.Prime 1789 := by norm_num1
private theorem prime_1873 : Nat.Prime 1873 := by norm_num1
private theorem prime_1877 : Nat.Prime 1877 := by norm_num1
private theorem prime_1889 : Nat.Prime 1889 := by norm_num1
private theorem prime_1907 : Nat.Prime 1907 := by norm_num1
private theorem prime_1913 : Nat.Prime 1913 := by norm_num1
private theorem prime_1933 : Nat.Prime 1933 := by norm_num1
private theorem prime_1949 : Nat.Prime 1949 := by norm_num1
private theorem prime_1951 : Nat.Prime 1951 := by norm_num1
private theorem prime_1979 : Nat.Prime 1979 := by norm_num1
private theorem prime_1999 : Nat.Prime 1999 := by norm_num1
private theorem prime_2011 : Nat.Prime 2011 := by norm_num1
private theorem prime_2027 : Nat.Prime 2027 := by norm_num1
private theorem prime_2029 : Nat.Prime 2029 := by norm_num1
private theorem prime_2069 : Nat.Prime 2069 := by norm_num1
private theorem prime_2087 : Nat.Prime 2087 := by norm_num1
private theorem prime_2113 : Nat.Prime 2113 := by norm_num1
private theorem prime_2129 : Nat.Prime 2129 := by norm_num1
private theorem prime_2143 : Nat.Prime 2143 := by norm_num1
private theorem prime_2153 : Nat.Prime 2153 := by norm_num1
private theorem prime_2179 : Nat.Prime 2179 := by norm_num1
private theorem prime_2221 : Nat.Prime 2221 := by norm_num1
private theorem prime_2239 : Nat.Prime 2239 := by norm_num1
private theorem prime_2251 : Nat.Prime 2251 := by norm_num1
private theorem prime_2267 : Nat.Prime 2267 := by norm_num1
private theorem prime_2281 : Nat.Prime 2281 := by norm_num1
private theorem prime_2287 : Nat.Prime 2287 := by norm_num1
private theorem prime_2297 : Nat.Prime 2297 := by norm_num1
private theorem prime_2341 : Nat.Prime 2341 := by norm_num1
private theorem prime_2357 : Nat.Prime 2357 := by norm_num1
private theorem prime_2383 : Nat.Prime 2383 := by norm_num1
private theorem prime_2399 : Nat.Prime 2399 := by norm_num1
private theorem prime_2417 : Nat.Prime 2417 := by norm_num1
private theorem prime_2423 : Nat.Prime 2423 := by norm_num1
private theorem prime_2437 : Nat.Prime 2437 := by norm_num1
private theorem prime_2521 : Nat.Prime 2521 := by norm_num1
private theorem prime_2677 : Nat.Prime 2677 := by norm_num1
private theorem prime_2683 : Nat.Prime 2683 := by norm_num1
private theorem prime_2693 : Nat.Prime 2693 := by norm_num1
private theorem prime_2699 : Nat.Prime 2699 := by norm_num1
private theorem prime_2749 : Nat.Prime 2749 := by norm_num1
private theorem prime_2777 : Nat.Prime 2777 := by norm_num1
private theorem prime_2819 : Nat.Prime 2819 := by norm_num1
private theorem prime_2851 : Nat.Prime 2851 := by norm_num1
private theorem prime_2857 : Nat.Prime 2857 := by norm_num1
private theorem prime_2903 : Nat.Prime 2903 := by norm_num1
private theorem prime_2953 : Nat.Prime 2953 := by norm_num1
private theorem prime_3001 : Nat.Prime 3001 := by norm_num1
private theorem prime_3119 : Nat.Prime 3119 := by norm_num1
private theorem prime_3209 : Nat.Prime 3209 := by norm_num1
private theorem prime_3221 : Nat.Prime 3221 := by norm_num1
private theorem prime_3251 : Nat.Prime 3251 := by norm_num1
private theorem prime_3257 : Nat.Prime 3257 := by norm_num1
private theorem prime_3271 : Nat.Prime 3271 := by norm_num1
private theorem prime_3331 : Nat.Prime 3331 := by norm_num1
private theorem prime_3457 : Nat.Prime 3457 := by norm_num1
private theorem prime_3461 : Nat.Prime 3461 := by norm_num1
private theorem prime_3527 : Nat.Prime 3527 := by norm_num1
private theorem prime_3541 : Nat.Prime 3541 := by norm_num1
private theorem prime_3547 : Nat.Prime 3547 := by norm_num1
private theorem prime_3559 : Nat.Prime 3559 := by norm_num1
private theorem prime_3701 : Nat.Prime 3701 := by norm_num1
private theorem prime_3767 : Nat.Prime 3767 := by norm_num1
private theorem prime_3833 : Nat.Prime 3833 := by norm_num1
private theorem prime_3847 : Nat.Prime 3847 := by norm_num1
private theorem prime_3851 : Nat.Prime 3851 := by norm_num1
private theorem prime_3911 : Nat.Prime 3911 := by norm_num1
private theorem prime_3943 : Nat.Prime 3943 := by norm_num1
private theorem prime_3967 : Nat.Prime 3967 := by norm_num1
private theorem prime_3989 : Nat.Prime 3989 := by norm_num1
private theorem prime_4001 : Nat.Prime 4001 := by norm_num1
private theorem prime_4057 : Nat.Prime 4057 := by norm_num1
private theorem prime_4099 : Nat.Prime 4099 := by norm_num1
private theorem prime_4217 : Nat.Prime 4217 := by norm_num1
private theorem prime_4327 : Nat.Prime 4327 := by norm_num1
private theorem prime_4517 : Nat.Prime 4517 := by norm_num1
private theorem prime_4523 : Nat.Prime 4523 := by norm_num1
private theorem prime_4547 : Nat.Prime 4547 := by norm_num1
private theorem prime_4583 : Nat.Prime 4583 := by norm_num1
private theorem prime_4639 : Nat.Prime 4639 := by norm_num1
private theorem prime_4673 : Nat.Prime 4673 := by norm_num1
private theorem prime_4783 : Nat.Prime 4783 := by norm_num1
private theorem prime_4787 : Nat.Prime 4787 := by norm_num1
private theorem prime_4793 : Nat.Prime 4793 := by norm_num1
private theorem prime_4801 : Nat.Prime 4801 := by norm_num1
private theorem prime_4831 : Nat.Prime 4831 := by norm_num1
private theorem prime_4889 : Nat.Prime 4889 := by norm_num1
private theorem prime_4943 : Nat.Prime 4943 := by norm_num1
private theorem prime_4957 : Nat.Prime 4957 := by norm_num1
private theorem prime_5009 : Nat.Prime 5009 := by norm_num1
private theorem prime_5011 : Nat.Prime 5011 := by norm_num1
private theorem prime_5333 : Nat.Prime 5333 := by norm_num1
private theorem prime_5413 : Nat.Prime 5413 := by norm_num1
private theorem prime_5419 : Nat.Prime 5419 := by norm_num1
private theorem prime_5431 : Nat.Prime 5431 := by norm_num1
private theorem prime_5623 : Nat.Prime 5623 := by norm_num1
private theorem prime_5693 : Nat.Prime 5693 := by norm_num1
private theorem prime_5791 : Nat.Prime 5791 := by norm_num1
private theorem prime_5843 : Nat.Prime 5843 := by norm_num1
private theorem prime_5927 : Nat.Prime 5927 := by norm_num1
private theorem prime_6029 : Nat.Prime 6029 := by norm_num1
private theorem prime_6131 : Nat.Prime 6131 := by norm_num1
private theorem prime_6133 : Nat.Prime 6133 := by norm_num1
private theorem prime_6211 : Nat.Prime 6211 := by norm_num1
private theorem prime_6247 : Nat.Prime 6247 := by norm_num1
private theorem prime_6301 : Nat.Prime 6301 := by norm_num1
private theorem prime_6379 : Nat.Prime 6379 := by norm_num1
private theorem prime_6421 : Nat.Prime 6421 := by norm_num1
private theorem prime_6473 : Nat.Prime 6473 := by norm_num1
private theorem prime_6481 : Nat.Prime 6481 := by norm_num1
private theorem prime_6553 : Nat.Prime 6553 := by norm_num1
private theorem prime_6607 : Nat.Prime 6607 := by norm_num1
private theorem prime_6761 : Nat.Prime 6761 := by norm_num1
private theorem prime_6857 : Nat.Prime 6857 := by norm_num1
private theorem prime_6917 : Nat.Prime 6917 := by norm_num1
private theorem prime_7019 : Nat.Prime 7019 := by norm_num1
private theorem prime_7079 : Nat.Prime 7079 := by norm_num1
private theorem prime_7121 : Nat.Prime 7121 := by norm_num1
private theorem prime_7247 : Nat.Prime 7247 := by norm_num1
private theorem prime_7331 : Nat.Prime 7331 := by norm_num1
private theorem prime_7499 : Nat.Prime 7499 := by norm_num1
private theorem prime_7573 : Nat.Prime 7573 := by norm_num1
private theorem prime_7823 : Nat.Prime 7823 := by norm_num1
private theorem prime_8089 : Nat.Prime 8089 := by norm_num1
private theorem prime_8707 : Nat.Prime 8707 := by norm_num1
private theorem prime_8753 : Nat.Prime 8753 := by norm_num1
private theorem prime_8861 : Nat.Prime 8861 := by norm_num1
private theorem prime_8893 : Nat.Prime 8893 := by norm_num1
private theorem prime_8963 : Nat.Prime 8963 := by norm_num1
private theorem prime_9029 : Nat.Prime 9029 := by norm_num1
private theorem prime_9151 : Nat.Prime 9151 := by norm_num1
private theorem prime_9311 : Nat.Prime 9311 := by norm_num1
private theorem prime_9391 : Nat.Prime 9391 := by norm_num1
private theorem prime_9397 : Nat.Prime 9397 := by norm_num1
private theorem prime_9497 : Nat.Prime 9497 := by norm_num1
private theorem prime_9679 : Nat.Prime 9679 := by norm_num1
private theorem prime_9733 : Nat.Prime 9733 := by norm_num1
private theorem prime_9901 : Nat.Prime 9901 := by norm_num1
private theorem prime_9929 : Nat.Prime 9929 := by norm_num1
private theorem prime_10093 : Nat.Prime 10093 := by norm_num1
private theorem prime_10253 : Nat.Prime 10253 := by norm_num1
private theorem prime_10273 : Nat.Prime 10273 := by norm_num1
private theorem prime_10487 : Nat.Prime 10487 := by norm_num1
private theorem prime_10729 : Nat.Prime 10729 := by norm_num1
private theorem prime_10771 : Nat.Prime 10771 := by norm_num1
private theorem prime_10939 : Nat.Prime 10939 := by norm_num1
private theorem prime_10973 : Nat.Prime 10973 := by norm_num1
private theorem prime_11423 : Nat.Prime 11423 := by norm_num1
private theorem prime_11579 : Nat.Prime 11579 := by norm_num1
private theorem prime_11597 : Nat.Prime 11597 := by norm_num1
private theorem prime_11681 : Nat.Prime 11681 := by norm_num1
private theorem prime_11813 : Nat.Prime 11813 := by norm_num1
private theorem prime_12301 : Nat.Prime 12301 := by norm_num1
private theorem prime_12497 : Nat.Prime 12497 := by norm_num1
private theorem prime_12553 : Nat.Prime 12553 := by norm_num1
private theorem prime_12613 : Nat.Prime 12613 := by norm_num1
private theorem prime_12647 : Nat.Prime 12647 := by norm_num1
private theorem prime_13229 : Nat.Prime 13229 := by norm_num1
private theorem prime_13619 : Nat.Prime 13619 := by norm_num1
private theorem prime_13679 : Nat.Prime 13679 := by norm_num1
private theorem prime_13711 : Nat.Prime 13711 := by norm_num1
private theorem prime_13723 : Nat.Prime 13723 := by norm_num1
private theorem prime_13879 : Nat.Prime 13879 := by norm_num1
private theorem prime_14081 : Nat.Prime 14081 := by norm_num1
private theorem prime_14221 : Nat.Prime 14221 := by norm_num1
private theorem prime_14293 : Nat.Prime 14293 := by norm_num1
private theorem prime_14621 : Nat.Prime 14621 := by norm_num1
private theorem prime_15313 : Nat.Prime 15313 := by norm_num1
private theorem prime_15461 : Nat.Prime 15461 := by norm_num1
private theorem prime_15497 : Nat.Prime 15497 := by norm_num1
private theorem prime_15679 : Nat.Prime 15679 := by norm_num1
private theorem prime_16001 : Nat.Prime 16001 := by norm_num1
private theorem prime_16217 : Nat.Prime 16217 := by norm_num1
private theorem prime_16411 : Nat.Prime 16411 := by norm_num1
private theorem prime_16417 : Nat.Prime 16417 := by norm_num1
private theorem prime_16421 : Nat.Prime 16421 := by norm_num1
private theorem prime_16427 : Nat.Prime 16427 := by norm_num1
private theorem prime_16433 : Nat.Prime 16433 := by norm_num1
private theorem prime_16447 : Nat.Prime 16447 := by norm_num1
private theorem prime_16451 : Nat.Prime 16451 := by norm_num1
private theorem prime_16453 : Nat.Prime 16453 := by norm_num1
private theorem prime_16477 : Nat.Prime 16477 := by norm_num1
private theorem prime_16481 : Nat.Prime 16481 := by norm_num1
private theorem prime_16487 : Nat.Prime 16487 := by norm_num1
private theorem prime_16493 : Nat.Prime 16493 := by norm_num1
private theorem prime_16519 : Nat.Prime 16519 := by norm_num1
private theorem prime_16529 : Nat.Prime 16529 := by norm_num1
private theorem prime_16547 : Nat.Prime 16547 := by norm_num1
private theorem prime_16553 : Nat.Prime 16553 := by norm_num1
private theorem prime_16561 : Nat.Prime 16561 := by norm_num1
private theorem prime_16567 : Nat.Prime 16567 := by norm_num1
private theorem prime_16573 : Nat.Prime 16573 := by norm_num1
private theorem prime_16603 : Nat.Prime 16603 := by norm_num1
private theorem prime_16607 : Nat.Prime 16607 := by norm_num1
private theorem prime_16619 : Nat.Prime 16619 := by norm_num1
private theorem prime_16631 : Nat.Prime 16631 := by norm_num1
private theorem prime_16633 : Nat.Prime 16633 := by norm_num1
private theorem prime_16649 : Nat.Prime 16649 := by norm_num1
private theorem prime_16651 : Nat.Prime 16651 := by norm_num1
private theorem prime_16657 : Nat.Prime 16657 := by norm_num1
private theorem prime_16661 : Nat.Prime 16661 := by norm_num1
private theorem prime_16673 : Nat.Prime 16673 := by norm_num1
private theorem prime_16691 : Nat.Prime 16691 := by norm_num1
private theorem prime_16787 : Nat.Prime 16787 := by norm_num1
private theorem prime_16981 : Nat.Prime 16981 := by norm_num1
private theorem prime_17041 : Nat.Prime 17041 := by norm_num1
private theorem prime_17351 : Nat.Prime 17351 := by norm_num1
private theorem prime_17519 : Nat.Prime 17519 := by norm_num1
private theorem prime_17627 : Nat.Prime 17627 := by norm_num1
private theorem prime_17789 : Nat.Prime 17789 := by norm_num1
private theorem prime_17837 : Nat.Prime 17837 := by norm_num1
private theorem prime_17939 : Nat.Prime 17939 := by norm_num1
private theorem prime_17989 : Nat.Prime 17989 := by norm_num1
private theorem prime_18311 : Nat.Prime 18311 := by norm_num1
private theorem prime_18493 : Nat.Prime 18493 := by norm_num1
private theorem prime_18617 : Nat.Prime 18617 := by norm_num1
private theorem prime_18911 : Nat.Prime 18911 := by norm_num1
private theorem prime_19183 : Nat.Prime 19183 := by norm_num1
private theorem prime_19571 : Nat.Prime 19571 := by norm_num1
private theorem prime_19777 : Nat.Prime 19777 := by norm_num1
private theorem prime_20443 : Nat.Prime 20443 := by norm_num1
private theorem prime_20479 : Nat.Prime 20479 := by norm_num1
private theorem prime_20731 : Nat.Prime 20731 := by norm_num1
private theorem prime_20849 : Nat.Prime 20849 := by norm_num1
private theorem prime_20897 : Nat.Prime 20897 := by norm_num1
private theorem prime_20903 : Nat.Prime 20903 := by norm_num1
private theorem prime_20981 : Nat.Prime 20981 := by norm_num1
private theorem prime_21013 : Nat.Prime 21013 := by norm_num1
private theorem prime_21221 : Nat.Prime 21221 := by norm_num1
private theorem prime_22271 : Nat.Prime 22271 := by norm_num1
private theorem prime_23327 : Nat.Prime 23327 := by norm_num1
private theorem prime_23747 : Nat.Prime 23747 := by norm_num1
private theorem prime_23801 : Nat.Prime 23801 := by norm_num1
private theorem prime_23873 : Nat.Prime 23873 := by norm_num1
private theorem prime_23929 : Nat.Prime 23929 := by norm_num1
private theorem prime_24023 : Nat.Prime 24023 := by norm_num1
private theorem prime_24083 : Nat.Prime 24083 := by norm_num1
private theorem prime_24281 : Nat.Prime 24281 := by norm_num1
private theorem prime_24359 : Nat.Prime 24359 := by norm_num1
private theorem prime_24509 : Nat.Prime 24509 := by norm_num1
private theorem prime_24793 : Nat.Prime 24793 := by norm_num1
private theorem prime_24967 : Nat.Prime 24967 := by norm_num1
private theorem prime_24977 : Nat.Prime 24977 := by norm_num1
private theorem prime_25117 : Nat.Prime 25117 := by norm_num1
private theorem prime_25349 : Nat.Prime 25349 := by norm_num1
private theorem prime_25943 : Nat.Prime 25943 := by norm_num1
private theorem prime_26539 : Nat.Prime 26539 := by norm_num1
private theorem prime_26557 : Nat.Prime 26557 := by norm_num1
private theorem prime_26737 : Nat.Prime 26737 := by norm_num1
private theorem prime_26953 : Nat.Prime 26953 := by norm_num1
private theorem prime_27143 : Nat.Prime 27143 := by norm_num1
private theorem prime_27427 : Nat.Prime 27427 := by norm_num1
private theorem prime_27689 : Nat.Prime 27689 := by norm_num1
private theorem prime_28057 : Nat.Prime 28057 := by norm_num1
private theorem prime_28211 : Nat.Prime 28211 := by norm_num1
private theorem prime_28277 : Nat.Prime 28277 := by norm_num1
private theorem prime_28477 : Nat.Prime 28477 := by norm_num1
private theorem prime_29173 : Nat.Prime 29173 := by norm_num1
private theorem prime_29221 : Nat.Prime 29221 := by norm_num1
private theorem prime_31069 : Nat.Prime 31069 := by norm_num1
private theorem prime_31397 : Nat.Prime 31397 := by norm_num1
private theorem prime_31799 : Nat.Prime 31799 := by norm_num1
private theorem prime_31991 : Nat.Prime 31991 := by norm_num1
private theorem prime_32119 : Nat.Prime 32119 := by norm_num1
private theorem prime_32609 : Nat.Prime 32609 := by norm_num1
private theorem prime_32693 : Nat.Prime 32693 := by norm_num1
private theorem prime_32707 : Nat.Prime 32707 := by norm_num1
private theorem prime_32713 : Nat.Prime 32713 := by norm_num1
private theorem prime_32717 : Nat.Prime 32717 := by norm_num1
private theorem prime_32719 : Nat.Prime 32719 := by norm_num1
private theorem prime_32749 : Nat.Prime 32749 := by norm_num1
private theorem prime_32869 : Nat.Prime 32869 := by norm_num1
private theorem prime_32911 : Nat.Prime 32911 := by norm_num1
private theorem prime_33083 : Nat.Prime 33083 := by norm_num1
private theorem prime_33151 : Nat.Prime 33151 := by norm_num1
private theorem prime_33247 : Nat.Prime 33247 := by norm_num1
private theorem prime_33287 : Nat.Prime 33287 := by norm_num1
private theorem prime_33413 : Nat.Prime 33413 := by norm_num1
private theorem prime_33547 : Nat.Prime 33547 := by norm_num1
private theorem prime_33809 : Nat.Prime 33809 := by norm_num1
private theorem prime_33889 : Nat.Prime 33889 := by norm_num1
private theorem prime_36017 : Nat.Prime 36017 := by norm_num1
private theorem prime_36887 : Nat.Prime 36887 := by norm_num1
private theorem prime_37013 : Nat.Prime 37013 := by norm_num1
private theorem prime_37057 : Nat.Prime 37057 := by norm_num1
private theorem prime_37087 : Nat.Prime 37087 := by norm_num1
private theorem prime_38239 : Nat.Prime 38239 := by norm_num1
private theorem prime_38273 : Nat.Prime 38273 := by norm_num1
private theorem prime_38377 : Nat.Prime 38377 := by norm_num1
private theorem prime_38609 : Nat.Prime 38609 := by norm_num1
private theorem prime_40787 : Nat.Prime 40787 := by norm_num1
private theorem prime_40949 : Nat.Prime 40949 := by norm_num1
private theorem prime_41851 : Nat.Prime 41851 := by norm_num1
private theorem prime_41893 : Nat.Prime 41893 := by norm_num1
private theorem prime_42221 : Nat.Prime 42221 := by norm_num1
private theorem prime_45641 : Nat.Prime 45641 := by norm_num1
private theorem prime_46103 : Nat.Prime 46103 := by norm_num1
private theorem prime_46183 : Nat.Prime 46183 := by norm_num1
private theorem prime_46301 : Nat.Prime 46301 := by norm_num1
private theorem prime_47917 : Nat.Prime 47917 := by norm_num1
private theorem prime_48299 : Nat.Prime 48299 := by norm_num1
private theorem prime_49559 : Nat.Prime 49559 := by norm_num1
private theorem prime_49871 : Nat.Prime 49871 := by norm_num1
private theorem prime_51949 : Nat.Prime 51949 := by norm_num1
private theorem prime_53759 : Nat.Prime 53759 := by norm_num1
private theorem prime_53773 : Nat.Prime 53773 := by norm_num1
private theorem prime_54101 : Nat.Prime 54101 := by norm_num1
private theorem prime_54133 : Nat.Prime 54133 := by norm_num1
private theorem prime_55439 : Nat.Prime 55439 := by norm_num1
private theorem prime_56131 : Nat.Prime 56131 := by norm_num1
private theorem prime_56611 : Nat.Prime 56611 := by norm_num1
private theorem prime_56659 : Nat.Prime 56659 := by norm_num1
private theorem prime_60343 : Nat.Prime 60343 := by norm_num1
private theorem prime_60887 : Nat.Prime 60887 := by norm_num1
private theorem prime_61253 : Nat.Prime 61253 := by norm_num1
private theorem prime_62053 : Nat.Prime 62053 := by norm_num1
private theorem prime_62383 : Nat.Prime 62383 := by norm_num1
private theorem prime_62801 : Nat.Prime 62801 := by norm_num1
private theorem prime_63241 : Nat.Prime 63241 := by norm_num1
private theorem prime_64853 : Nat.Prime 64853 := by norm_num1
private theorem prime_64901 : Nat.Prime 64901 := by norm_num1
private theorem prime_67751 : Nat.Prime 67751 :=
  row_sound (p:=67751) (a:=13) (fs:=[(2,1),(5,3),(271,1)]) ⟨prime_2,prime_5,prime_271⟩ (by decide +kernel)
private theorem prime_67807 : Nat.Prime 67807 :=
  row_sound (p:=67807) (a:=3) (fs:=[(2,1),(3,2),(3767,1)]) ⟨prime_2,prime_3,prime_3767⟩ (by decide +kernel)
private theorem prime_70501 : Nat.Prime 70501 :=
  row_sound (p:=70501) (a:=2) (fs:=[(2,2),(3,1),(5,3),(47,1)]) ⟨prime_2,prime_3,prime_5,prime_47⟩ (by decide +kernel)
private theorem prime_71081 : Nat.Prime 71081 :=
  row_sound (p:=71081) (a:=3) (fs:=[(2,3),(5,1),(1777,1)]) ⟨prime_2,prime_5,prime_1777⟩ (by decide +kernel)
private theorem prime_71167 : Nat.Prime 71167 :=
  row_sound (p:=71167) (a:=3) (fs:=[(2,1),(3,1),(29,1),(409,1)]) ⟨prime_2,prime_3,prime_29,prime_409⟩ (by decide +kernel)
private theorem prime_78607 : Nat.Prime 78607 :=
  row_sound (p:=78607) (a:=3) (fs:=[(2,1),(3,2),(11,1),(397,1)]) ⟨prime_2,prime_3,prime_11,prime_397⟩ (by decide +kernel)
private theorem prime_80167 : Nat.Prime 80167 :=
  row_sound (p:=80167) (a:=3) (fs:=[(2,1),(3,1),(31,1),(431,1)]) ⟨prime_2,prime_3,prime_31,prime_431⟩ (by decide +kernel)
private theorem prime_80651 : Nat.Prime 80651 :=
  row_sound (p:=80651) (a:=2) (fs:=[(2,1),(5,2),(1613,1)]) ⟨prime_2,prime_5,prime_1613⟩ (by decide +kernel)
private theorem prime_81899 : Nat.Prime 81899 :=
  row_sound (p:=81899) (a:=2) (fs:=[(2,1),(40949,1)]) ⟨prime_2,prime_40949⟩ (by decide +kernel)
private theorem prime_81929 : Nat.Prime 81929 :=
  row_sound (p:=81929) (a:=3) (fs:=[(2,3),(7,2),(11,1),(19,1)]) ⟨prime_2,prime_7,prime_11,prime_19⟩ (by decide +kernel)
private theorem prime_84059 : Nat.Prime 84059 :=
  row_sound (p:=84059) (a:=2) (fs:=[(2,1),(13,1),(53,1),(61,1)]) ⟨prime_2,prime_13,prime_53,prime_61⟩ (by decide +kernel)
private theorem prime_84443 : Nat.Prime 84443 :=
  row_sound (p:=84443) (a:=2) (fs:=[(2,1),(42221,1)]) ⟨prime_2,prime_42221⟩ (by decide +kernel)
private theorem prime_84761 : Nat.Prime 84761 :=
  row_sound (p:=84761) (a:=7) (fs:=[(2,3),(5,1),(13,1),(163,1)]) ⟨prime_2,prime_5,prime_13,prime_163⟩ (by decide +kernel)
private theorem prime_85817 : Nat.Prime 85817 :=
  row_sound (p:=85817) (a:=3) (fs:=[(2,3),(17,1),(631,1)]) ⟨prime_2,prime_17,prime_631⟩ (by decide +kernel)
private theorem prime_86579 : Nat.Prime 86579 :=
  row_sound (p:=86579) (a:=2) (fs:=[(2,1),(73,1),(593,1)]) ⟨prime_2,prime_73,prime_593⟩ (by decide +kernel)
private theorem prime_87211 : Nat.Prime 87211 :=
  row_sound (p:=87211) (a:=13) (fs:=[(2,1),(3,3),(5,1),(17,1),(19,1)]) ⟨prime_2,prime_3,prime_5,prime_17,prime_19⟩ (by decide +kernel)
private theorem prime_87359 : Nat.Prime 87359 :=
  row_sound (p:=87359) (a:=19) (fs:=[(2,1),(31,1),(1409,1)]) ⟨prime_2,prime_31,prime_1409⟩ (by decide +kernel)
private theorem prime_88811 : Nat.Prime 88811 :=
  row_sound (p:=88811) (a:=2) (fs:=[(2,1),(5,1),(83,1),(107,1)]) ⟨prime_2,prime_5,prime_83,prime_107⟩ (by decide +kernel)
private theorem prime_91283 : Nat.Prime 91283 :=
  row_sound (p:=91283) (a:=2) (fs:=[(2,1),(45641,1)]) ⟨prime_2,prime_45641⟩ (by decide +kernel)
private theorem prime_97613 : Nat.Prime 97613 :=
  row_sound (p:=97613) (a:=2) (fs:=[(2,2),(23,1),(1061,1)]) ⟨prime_2,prime_23,prime_1061⟩ (by decide +kernel)
private theorem prime_98129 : Nat.Prime 98129 :=
  row_sound (p:=98129) (a:=3) (fs:=[(2,4),(6133,1)]) ⟨prime_2,prime_6133⟩ (by decide +kernel)
private theorem prime_102059 : Nat.Prime 102059 :=
  row_sound (p:=102059) (a:=2) (fs:=[(2,1),(11,1),(4639,1)]) ⟨prime_2,prime_11,prime_4639⟩ (by decide +kernel)
private theorem prime_102953 : Nat.Prime 102953 :=
  row_sound (p:=102953) (a:=3) (fs:=[(2,3),(17,1),(757,1)]) ⟨prime_2,prime_17,prime_757⟩ (by decide +kernel)
private theorem prime_104849 : Nat.Prime 104849 :=
  row_sound (p:=104849) (a:=3) (fs:=[(2,4),(6553,1)]) ⟨prime_2,prime_6553⟩ (by decide +kernel)
private theorem prime_106331 : Nat.Prime 106331 :=
  row_sound (p:=106331) (a:=7) (fs:=[(2,1),(5,1),(7,3),(31,1)]) ⟨prime_2,prime_5,prime_7,prime_31⟩ (by decide +kernel)
private theorem prime_107209 : Nat.Prime 107209 :=
  row_sound (p:=107209) (a:=13) (fs:=[(2,3),(3,2),(1489,1)]) ⟨prime_2,prime_3,prime_1489⟩ (by decide +kernel)
private theorem prime_113909 : Nat.Prime 113909 :=
  row_sound (p:=113909) (a:=2) (fs:=[(2,2),(28477,1)]) ⟨prime_2,prime_28477⟩ (by decide +kernel)
private theorem prime_117443 : Nat.Prime 117443 :=
  row_sound (p:=117443) (a:=2) (fs:=[(2,1),(13,1),(4517,1)]) ⟨prime_2,prime_13,prime_4517⟩ (by decide +kernel)
private theorem prime_120097 : Nat.Prime 120097 :=
  row_sound (p:=120097) (a:=5) (fs:=[(2,5),(3,3),(139,1)]) ⟨prime_2,prime_3,prime_139⟩ (by decide +kernel)
private theorem prime_123581 : Nat.Prime 123581 :=
  row_sound (p:=123581) (a:=2) (fs:=[(2,2),(5,1),(37,1),(167,1)]) ⟨prime_2,prime_5,prime_37,prime_167⟩ (by decide +kernel)
private theorem prime_126223 : Nat.Prime 126223 :=
  row_sound (p:=126223) (a:=6) (fs:=[(2,1),(3,1),(109,1),(193,1)]) ⟨prime_2,prime_3,prime_109,prime_193⟩ (by decide +kernel)
private theorem prime_129707 : Nat.Prime 129707 :=
  row_sound (p:=129707) (a:=2) (fs:=[(2,1),(64853,1)]) ⟨prime_2,prime_64853⟩ (by decide +kernel)
private theorem prime_129803 : Nat.Prime 129803 :=
  row_sound (p:=129803) (a:=2) (fs:=[(2,1),(64901,1)]) ⟨prime_2,prime_64901⟩ (by decide +kernel)
private theorem prime_135049 : Nat.Prime 135049 :=
  row_sound (p:=135049) (a:=7) (fs:=[(2,3),(3,1),(17,1),(331,1)]) ⟨prime_2,prime_3,prime_17,prime_331⟩ (by decide +kernel)
private theorem prime_147613 : Nat.Prime 147613 :=
  row_sound (p:=147613) (a:=2) (fs:=[(2,2),(3,1),(12301,1)]) ⟨prime_2,prime_3,prime_12301⟩ (by decide +kernel)
private theorem prime_151057 : Nat.Prime 151057 :=
  row_sound (p:=151057) (a:=10) (fs:=[(2,4),(3,2),(1049,1)]) ⟨prime_2,prime_3,prime_1049⟩ (by decide +kernel)
private theorem prime_152777 : Nat.Prime 152777 :=
  row_sound (p:=152777) (a:=3) (fs:=[(2,3),(13,2),(113,1)]) ⟨prime_2,prime_13,prime_113⟩ (by decide +kernel)
private theorem prime_154877 : Nat.Prime 154877 :=
  row_sound (p:=154877) (a:=2) (fs:=[(2,2),(31,1),(1249,1)]) ⟨prime_2,prime_31,prime_1249⟩ (by decide +kernel)
private theorem prime_157523 : Nat.Prime 157523 :=
  row_sound (p:=157523) (a:=2) (fs:=[(2,1),(17,1),(41,1),(113,1)]) ⟨prime_2,prime_17,prime_41,prime_113⟩ (by decide +kernel)
private theorem prime_158563 : Nat.Prime 158563 :=
  row_sound (p:=158563) (a:=2) (fs:=[(2,1),(3,2),(23,1),(383,1)]) ⟨prime_2,prime_3,prime_23,prime_383⟩ (by decide +kernel)
private theorem prime_159499 : Nat.Prime 159499 :=
  row_sound (p:=159499) (a:=3) (fs:=[(2,1),(3,2),(8861,1)]) ⟨prime_2,prime_3,prime_8861⟩ (by decide +kernel)
private theorem prime_162859 : Nat.Prime 162859 :=
  row_sound (p:=162859) (a:=10) (fs:=[(2,1),(3,1),(27143,1)]) ⟨prime_2,prime_3,prime_27143⟩ (by decide +kernel)
private theorem prime_164471 : Nat.Prime 164471 :=
  row_sound (p:=164471) (a:=13) (fs:=[(2,1),(5,1),(16447,1)]) ⟨prime_2,prime_5,prime_16447⟩ (by decide +kernel)
private theorem prime_165701 : Nat.Prime 165701 :=
  row_sound (p:=165701) (a:=2) (fs:=[(2,2),(5,2),(1657,1)]) ⟨prime_2,prime_5,prime_1657⟩ (by decide +kernel)
private theorem prime_166237 : Nat.Prime 166237 :=
  row_sound (p:=166237) (a:=2) (fs:=[(2,2),(3,1),(7,1),(1979,1)]) ⟨prime_2,prime_3,prime_7,prime_1979⟩ (by decide +kernel)
private theorem prime_176531 : Nat.Prime 176531 :=
  row_sound (p:=176531) (a:=6) (fs:=[(2,1),(5,1),(127,1),(139,1)]) ⟨prime_2,prime_5,prime_127,prime_139⟩ (by decide +kernel)
private theorem prime_178481 : Nat.Prime 178481 :=
  row_sound (p:=178481) (a:=3) (fs:=[(2,4),(5,1),(23,1),(97,1)]) ⟨prime_2,prime_5,prime_23,prime_97⟩ (by decide +kernel)
private theorem prime_181903 : Nat.Prime 181903 :=
  row_sound (p:=181903) (a:=3) (fs:=[(2,1),(3,1),(7,1),(61,1),(71,1)]) ⟨prime_2,prime_3,prime_7,prime_61,prime_71⟩ (by decide +kernel)
private theorem prime_185123 : Nat.Prime 185123 :=
  row_sound (p:=185123) (a:=2) (fs:=[(2,1),(7,2),(1889,1)]) ⟨prime_2,prime_7,prime_1889⟩ (by decide +kernel)
private theorem prime_186757 : Nat.Prime 186757 :=
  row_sound (p:=186757) (a:=5) (fs:=[(2,2),(3,1),(79,1),(197,1)]) ⟨prime_2,prime_3,prime_79,prime_197⟩ (by decide +kernel)
private theorem prime_186793 : Nat.Prime 186793 :=
  row_sound (p:=186793) (a:=7) (fs:=[(2,3),(3,1),(43,1),(181,1)]) ⟨prime_2,prime_3,prime_43,prime_181⟩ (by decide +kernel)
private theorem prime_189887 : Nat.Prime 189887 :=
  row_sound (p:=189887) (a:=5) (fs:=[(2,1),(19,2),(263,1)]) ⟨prime_2,prime_19,prime_263⟩ (by decide +kernel)
private theorem prime_191831 : Nat.Prime 191831 :=
  row_sound (p:=191831) (a:=17) (fs:=[(2,1),(5,1),(19183,1)]) ⟨prime_2,prime_5,prime_19183⟩ (by decide +kernel)
private theorem prime_196187 : Nat.Prime 196187 :=
  row_sound (p:=196187) (a:=2) (fs:=[(2,1),(233,1),(421,1)]) ⟨prime_2,prime_233,prime_421⟩ (by decide +kernel)
private theorem prime_213589 : Nat.Prime 213589 :=
  row_sound (p:=213589) (a:=6) (fs:=[(2,2),(3,2),(17,1),(349,1)]) ⟨prime_2,prime_3,prime_17,prime_349⟩ (by decide +kernel)
private theorem prime_226637 : Nat.Prime 226637 :=
  row_sound (p:=226637) (a:=2) (fs:=[(2,2),(56659,1)]) ⟨prime_2,prime_56659⟩ (by decide +kernel)
private theorem prime_232409 : Nat.Prime 232409 :=
  row_sound (p:=232409) (a:=3) (fs:=[(2,3),(11,1),(19,1),(139,1)]) ⟨prime_2,prime_11,prime_19,prime_139⟩ (by decide +kernel)
private theorem prime_247711 : Nat.Prime 247711 :=
  row_sound (p:=247711) (a:=6) (fs:=[(2,1),(3,1),(5,1),(23,1),(359,1)]) ⟨prime_2,prime_3,prime_5,prime_23,prime_359⟩ (by decide +kernel)
private theorem prime_249383 : Nat.Prime 249383 :=
  row_sound (p:=249383) (a:=5) (fs:=[(2,1),(7,1),(47,1),(379,1)]) ⟨prime_2,prime_7,prime_47,prime_379⟩ (by decide +kernel)
private theorem prime_249671 : Nat.Prime 249671 :=
  row_sound (p:=249671) (a:=7) (fs:=[(2,1),(5,1),(24967,1)]) ⟨prime_2,prime_5,prime_24967⟩ (by decide +kernel)
private theorem prime_249881 : Nat.Prime 249881 :=
  row_sound (p:=249881) (a:=3) (fs:=[(2,3),(5,1),(6247,1)]) ⟨prime_2,prime_5,prime_6247⟩ (by decide +kernel)
private theorem prime_260873 : Nat.Prime 260873 :=
  row_sound (p:=260873) (a:=3) (fs:=[(2,3),(32609,1)]) ⟨prime_2,prime_32609⟩ (by decide +kernel)
private theorem prime_261977 : Nat.Prime 261977 :=
  row_sound (p:=261977) (a:=3) (fs:=[(2,3),(11,1),(13,1),(229,1)]) ⟨prime_2,prime_11,prime_13,prime_229⟩ (by decide +kernel)
private theorem prime_262657 : Nat.Prime 262657 :=
  row_sound (p:=262657) (a:=5) (fs:=[(2,9),(3,3),(19,1)]) ⟨prime_2,prime_3,prime_19⟩ (by decide +kernel)
private theorem prime_274951 : Nat.Prime 274951 :=
  row_sound (p:=274951) (a:=3) (fs:=[(2,1),(3,2),(5,2),(13,1),(47,1)]) ⟨prime_2,prime_3,prime_5,prime_13,prime_47⟩ (by decide +kernel)
private theorem prime_309623 : Nat.Prime 309623 :=
  row_sound (p:=309623) (a:=5) (fs:=[(2,1),(149,1),(1039,1)]) ⟨prime_2,prime_149,prime_1039⟩ (by decide +kernel)
private theorem prime_312709 : Nat.Prime 312709 :=
  row_sound (p:=312709) (a:=7) (fs:=[(2,2),(3,1),(11,1),(23,1),(103,1)]) ⟨prime_2,prime_3,prime_11,prime_23,prime_103⟩ (by decide +kernel)
private theorem prime_313373 : Nat.Prime 313373 :=
  row_sound (p:=313373) (a:=2) (fs:=[(2,2),(157,1),(499,1)]) ⟨prime_2,prime_157,prime_499⟩ (by decide +kernel)
private theorem prime_315109 : Nat.Prime 315109 :=
  row_sound (p:=315109) (a:=2) (fs:=[(2,2),(3,2),(8753,1)]) ⟨prime_2,prime_3,prime_8753⟩ (by decide +kernel)
private theorem prime_319567 : Nat.Prime 319567 :=
  row_sound (p:=319567) (a:=5) (fs:=[(2,1),(3,1),(13,1),(17,1),(241,1)]) ⟨prime_2,prime_3,prime_13,prime_17,prime_241⟩ (by decide +kernel)
private theorem prime_320179 : Nat.Prime 320179 :=
  row_sound (p:=320179) (a:=2) (fs:=[(2,1),(3,1),(17,1),(43,1),(73,1)]) ⟨prime_2,prime_3,prime_17,prime_43,prime_73⟩ (by decide +kernel)
private theorem prime_345923 : Nat.Prime 345923 :=
  row_sound (p:=345923) (a:=2) (fs:=[(2,1),(257,1),(673,1)]) ⟨prime_2,prime_257,prime_673⟩ (by decide +kernel)
private theorem prime_355343 : Nat.Prime 355343 :=
  row_sound (p:=355343) (a:=5) (fs:=[(2,1),(13,1),(79,1),(173,1)]) ⟨prime_2,prime_13,prime_79,prime_173⟩ (by decide +kernel)
private theorem prime_359353 : Nat.Prime 359353 :=
  row_sound (p:=359353) (a:=10) (fs:=[(2,3),(3,2),(7,1),(23,1),(31,1)]) ⟨prime_2,prime_3,prime_7,prime_23,prime_31⟩ (by decide +kernel)
private theorem prime_369983 : Nat.Prime 369983 :=
  row_sound (p:=369983) (a:=5) (fs:=[(2,1),(29,1),(6379,1)]) ⟨prime_2,prime_29,prime_6379⟩ (by decide +kernel)
private theorem prime_370387 : Nat.Prime 370387 :=
  row_sound (p:=370387) (a:=5) (fs:=[(2,1),(3,3),(19,3)]) ⟨prime_2,prime_3,prime_19⟩ (by decide +kernel)
private theorem prime_376147 : Nat.Prime 376147 :=
  row_sound (p:=376147) (a:=3) (fs:=[(2,1),(3,2),(20897,1)]) ⟨prime_2,prime_3,prime_20897⟩ (by decide +kernel)
private theorem prime_379009 : Nat.Prime 379009 :=
  row_sound (p:=379009) (a:=13) (fs:=[(2,7),(3,2),(7,1),(47,1)]) ⟨prime_2,prime_3,prime_7,prime_47⟩ (by decide +kernel)
private theorem prime_394759 : Nat.Prime 394759 :=
  row_sound (p:=394759) (a:=6) (fs:=[(2,1),(3,2),(7,1),(13,1),(241,1)]) ⟨prime_2,prime_3,prime_7,prime_13,prime_241⟩ (by decide +kernel)
private theorem prime_398969 : Nat.Prime 398969 :=
  row_sound (p:=398969) (a:=3) (fs:=[(2,3),(49871,1)]) ⟨prime_2,prime_49871⟩ (by decide +kernel)
private theorem prime_410453 : Nat.Prime 410453 :=
  row_sound (p:=410453) (a:=2) (fs:=[(2,2),(7,1),(107,1),(137,1)]) ⟨prime_2,prime_7,prime_107,prime_137⟩ (by decide +kernel)
private theorem prime_426089 : Nat.Prime 426089 :=
  row_sound (p:=426089) (a:=3) (fs:=[(2,3),(13,1),(17,1),(241,1)]) ⟨prime_2,prime_13,prime_17,prime_241⟩ (by decide +kernel)
private theorem prime_442501 : Nat.Prime 442501 :=
  row_sound (p:=442501) (a:=6) (fs:=[(2,2),(3,1),(5,4),(59,1)]) ⟨prime_2,prime_3,prime_5,prime_59⟩ (by decide +kernel)
private theorem prime_442963 : Nat.Prime 442963 :=
  row_sound (p:=442963) (a:=2) (fs:=[(2,1),(3,3),(13,1),(631,1)]) ⟨prime_2,prime_3,prime_13,prime_631⟩ (by decide +kernel)
private theorem prime_443231 : Nat.Prime 443231 :=
  row_sound (p:=443231) (a:=17) (fs:=[(2,1),(5,1),(127,1),(349,1)]) ⟨prime_2,prime_5,prime_127,prime_349⟩ (by decide +kernel)
private theorem prime_444523 : Nat.Prime 444523 :=
  row_sound (p:=444523) (a:=2) (fs:=[(2,1),(3,1),(13,1),(41,1),(139,1)]) ⟨prime_2,prime_3,prime_13,prime_41,prime_139⟩ (by decide +kernel)
private theorem prime_445699 : Nat.Prime 445699 :=
  row_sound (p:=445699) (a:=2) (fs:=[(2,1),(3,2),(11,1),(2251,1)]) ⟨prime_2,prime_3,prime_11,prime_2251⟩ (by decide +kernel)
private theorem prime_468803 : Nat.Prime 468803 :=
  row_sound (p:=468803) (a:=2) (fs:=[(2,1),(157,1),(1493,1)]) ⟨prime_2,prime_157,prime_1493⟩ (by decide +kernel)
private theorem prime_470881 : Nat.Prime 470881 :=
  row_sound (p:=470881) (a:=7) (fs:=[(2,5),(3,3),(5,1),(109,1)]) ⟨prime_2,prime_3,prime_5,prime_109⟩ (by decide +kernel)
private theorem prime_477361 : Nat.Prime 477361 :=
  row_sound (p:=477361) (a:=14) (fs:=[(2,4),(3,3),(5,1),(13,1),(17,1)]) ⟨prime_2,prime_3,prime_5,prime_13,prime_17⟩ (by decide +kernel)
private theorem prime_484243 : Nat.Prime 484243 :=
  row_sound (p:=484243) (a:=3) (fs:=[(2,1),(3,1),(11,2),(23,1),(29,1)]) ⟨prime_2,prime_3,prime_11,prime_23,prime_29⟩ (by decide +kernel)
private theorem prime_503791 : Nat.Prime 503791 :=
  row_sound (p:=503791) (a:=19) (fs:=[(2,1),(3,1),(5,1),(7,1),(2399,1)]) ⟨prime_2,prime_3,prime_5,prime_7,prime_2399⟩ (by decide +kernel)
private theorem prime_505877 : Nat.Prime 505877 :=
  row_sound (p:=505877) (a:=3) (fs:=[(2,2),(7,2),(29,1),(89,1)]) ⟨prime_2,prime_7,prime_29,prime_89⟩ (by decide +kernel)
private theorem prime_516223 : Nat.Prime 516223 :=
  row_sound (p:=516223) (a:=6) (fs:=[(2,1),(3,2),(7,1),(17,1),(241,1)]) ⟨prime_2,prime_3,prime_7,prime_17,prime_241⟩ (by decide +kernel)
private theorem prime_518509 : Nat.Prime 518509 :=
  row_sound (p:=518509) (a:=7) (fs:=[(2,2),(3,3),(4801,1)]) ⟨prime_2,prime_3,prime_4801⟩ (by decide +kernel)
private theorem prime_541201 : Nat.Prime 541201 :=
  row_sound (p:=541201) (a:=14) (fs:=[(2,4),(3,1),(5,2),(11,1),(41,1)]) ⟨prime_2,prime_3,prime_5,prime_11,prime_41⟩ (by decide +kernel)
private theorem prime_567997 : Nat.Prime 567997 :=
  row_sound (p:=567997) (a:=2) (fs:=[(2,2),(3,1),(11,1),(13,1),(331,1)]) ⟨prime_2,prime_3,prime_11,prime_13,prime_331⟩ (by decide +kernel)
private theorem prime_571721 : Nat.Prime 571721 :=
  row_sound (p:=571721) (a:=3) (fs:=[(2,3),(5,1),(14293,1)]) ⟨prime_2,prime_5,prime_14293⟩ (by decide +kernel)
private theorem prime_581029 : Nat.Prime 581029 :=
  row_sound (p:=581029) (a:=6) (fs:=[(2,2),(3,1),(7,1),(6917,1)]) ⟨prime_2,prime_3,prime_7,prime_6917⟩ (by decide +kernel)
private theorem prime_616843 : Nat.Prime 616843 :=
  row_sound (p:=616843) (a:=5) (fs:=[(2,1),(3,3),(11423,1)]) ⟨prime_2,prime_3,prime_11423⟩ (by decide +kernel)
private theorem prime_644519 : Nat.Prime 644519 :=
  row_sound (p:=644519) (a:=7) (fs:=[(2,1),(7,1),(19,1),(2423,1)]) ⟨prime_2,prime_7,prime_19,prime_2423⟩ (by decide +kernel)
private theorem prime_664537 : Nat.Prime 664537 :=
  row_sound (p:=664537) (a:=7) (fs:=[(2,3),(3,1),(27689,1)]) ⟨prime_2,prime_3,prime_27689⟩ (by decide +kernel)
private theorem prime_672473 : Nat.Prime 672473 :=
  row_sound (p:=672473) (a:=3) (fs:=[(2,3),(84059,1)]) ⟨prime_2,prime_84059⟩ (by decide +kernel)
private theorem prime_673573 : Nat.Prime 673573 :=
  row_sound (p:=673573) (a:=2) (fs:=[(2,2),(3,1),(56131,1)]) ⟨prime_2,prime_3,prime_56131⟩ (by decide +kernel)
private theorem prime_688763 : Nat.Prime 688763 :=
  row_sound (p:=688763) (a:=2) (fs:=[(2,1),(521,1),(661,1)]) ⟨prime_2,prime_521,prime_661⟩ (by decide +kernel)
private theorem prime_692239 : Nat.Prime 692239 :=
  row_sound (p:=692239) (a:=6) (fs:=[(2,1),(3,1),(113,1),(1021,1)]) ⟨prime_2,prime_3,prime_113,prime_1021⟩ (by decide +kernel)
private theorem prime_735271 : Nat.Prime 735271 :=
  row_sound (p:=735271) (a:=39) (fs:=[(2,1),(3,1),(5,1),(24509,1)]) ⟨prime_2,prime_3,prime_5,prime_24509⟩ (by decide +kernel)
private theorem prime_739967 : Nat.Prime 739967 :=
  row_sound (p:=739967) (a:=5) (fs:=[(2,1),(369983,1)]) ⟨prime_2,prime_369983⟩ (by decide +kernel)
private theorem prime_741809 : Nat.Prime 741809 :=
  row_sound (p:=741809) (a:=3) (fs:=[(2,4),(71,1),(653,1)]) ⟨prime_2,prime_71,prime_653⟩ (by decide +kernel)
private theorem prime_770129 : Nat.Prime 770129 :=
  row_sound (p:=770129) (a:=3) (fs:=[(2,4),(127,1),(379,1)]) ⟨prime_2,prime_127,prime_379⟩ (by decide +kernel)
private theorem prime_773249 : Nat.Prime 773249 :=
  row_sound (p:=773249) (a:=6) (fs:=[(2,7),(7,1),(863,1)]) ⟨prime_2,prime_7,prime_863⟩ (by decide +kernel)
private theorem prime_785033 : Nat.Prime 785033 :=
  row_sound (p:=785033) (a:=3) (fs:=[(2,3),(98129,1)]) ⟨prime_2,prime_98129⟩ (by decide +kernel)
private theorem prime_790099 : Nat.Prime 790099 :=
  row_sound (p:=790099) (a:=2) (fs:=[(2,1),(3,1),(37,1),(3559,1)]) ⟨prime_2,prime_3,prime_37,prime_3559⟩ (by decide +kernel)
private theorem prime_796171 : Nat.Prime 796171 :=
  row_sound (p:=796171) (a:=2) (fs:=[(2,1),(3,1),(5,1),(26539,1)]) ⟨prime_2,prime_3,prime_5,prime_26539⟩ (by decide +kernel)
private theorem prime_796921 : Nat.Prime 796921 :=
  row_sound (p:=796921) (a:=7) (fs:=[(2,3),(3,1),(5,1),(29,1),(229,1)]) ⟨prime_2,prime_3,prime_5,prime_29,prime_229⟩ (by decide +kernel)
private theorem prime_804983 : Nat.Prime 804983 :=
  row_sound (p:=804983) (a:=5) (fs:=[(2,1),(29,1),(13879,1)]) ⟨prime_2,prime_29,prime_13879⟩ (by decide +kernel)
private theorem prime_813443 : Nat.Prime 813443 :=
  row_sound (p:=813443) (a:=2) (fs:=[(2,1),(7,1),(97,1),(599,1)]) ⟨prime_2,prime_7,prime_97,prime_599⟩ (by decide +kernel)
private theorem prime_822169 : Nat.Prime 822169 :=
  row_sound (p:=822169) (a:=11) (fs:=[(2,3),(3,2),(19,1),(601,1)]) ⟨prime_2,prime_3,prime_19,prime_601⟩ (by decide +kernel)
private theorem prime_832631 : Nat.Prime 832631 :=
  row_sound (p:=832631) (a:=7) (fs:=[(2,1),(5,1),(53,1),(1571,1)]) ⟨prime_2,prime_5,prime_53,prime_1571⟩ (by decide +kernel)
private theorem prime_886463 : Nat.Prime 886463 :=
  row_sound (p:=886463) (a:=5) (fs:=[(2,1),(443231,1)]) ⟨prime_2,prime_443231⟩ (by decide +kernel)
private theorem prime_975827 : Nat.Prime 975827 :=
  row_sound (p:=975827) (a:=2) (fs:=[(2,1),(397,1),(1229,1)]) ⟨prime_2,prime_397,prime_1229⟩ (by decide +kernel)
private theorem prime_1014953 : Nat.Prime 1014953 :=
  row_sound (p:=1014953) (a:=3) (fs:=[(2,3),(293,1),(433,1)]) ⟨prime_2,prime_293,prime_433⟩ (by decide +kernel)
private theorem prime_1020353 : Nat.Prime 1020353 :=
  row_sound (p:=1020353) (a:=3) (fs:=[(2,6),(107,1),(149,1)]) ⟨prime_2,prime_107,prime_149⟩ (by decide +kernel)
private theorem prime_1025417 : Nat.Prime 1025417 :=
  row_sound (p:=1025417) (a:=3) (fs:=[(2,3),(7,1),(18311,1)]) ⟨prime_2,prime_7,prime_18311⟩ (by decide +kernel)
private theorem prime_1064689 : Nat.Prime 1064689 :=
  row_sound (p:=1064689) (a:=7) (fs:=[(2,4),(3,1),(41,1),(541,1)]) ⟨prime_2,prime_3,prime_41,prime_541⟩ (by decide +kernel)
private theorem prime_1075561 : Nat.Prime 1075561 :=
  row_sound (p:=1075561) (a:=26) (fs:=[(2,3),(3,1),(5,1),(8963,1)]) ⟨prime_2,prime_3,prime_5,prime_8963⟩ (by decide +kernel)
private theorem prime_1084313 : Nat.Prime 1084313 :=
  row_sound (p:=1084313) (a:=3) (fs:=[(2,3),(23,1),(71,1),(83,1)]) ⟨prime_2,prime_23,prime_71,prime_83⟩ (by decide +kernel)
private theorem prime_1112611 : Nat.Prime 1112611 :=
  row_sound (p:=1112611) (a:=11) (fs:=[(2,1),(3,1),(5,1),(37087,1)]) ⟨prime_2,prime_3,prime_5,prime_37087⟩ (by decide +kernel)
private theorem prime_1209763 : Nat.Prime 1209763 :=
  row_sound (p:=1209763) (a:=2) (fs:=[(2,1),(3,3),(43,1),(521,1)]) ⟨prime_2,prime_3,prime_43,prime_521⟩ (by decide +kernel)
private theorem prime_1254373 : Nat.Prime 1254373 :=
  row_sound (p:=1254373) (a:=5) (fs:=[(2,2),(3,1),(7,1),(109,1),(137,1)]) ⟨prime_2,prime_3,prime_7,prime_109,prime_137⟩ (by decide +kernel)
private theorem prime_1261301 : Nat.Prime 1261301 :=
  row_sound (p:=1261301) (a:=2) (fs:=[(2,2),(5,2),(12613,1)]) ⟨prime_2,prime_5,prime_12613⟩ (by decide +kernel)
private theorem prime_1276147 : Nat.Prime 1276147 :=
  row_sound (p:=1276147) (a:=2) (fs:=[(2,1),(3,2),(31,1),(2287,1)]) ⟨prime_2,prime_3,prime_31,prime_2287⟩ (by decide +kernel)
private theorem prime_1289039 : Nat.Prime 1289039 :=
  row_sound (p:=1289039) (a:=11) (fs:=[(2,1),(644519,1)]) ⟨prime_2,prime_644519⟩ (by decide +kernel)
private theorem prime_1316311 : Nat.Prime 1316311 :=
  row_sound (p:=1316311) (a:=3) (fs:=[(2,1),(3,1),(5,1),(17,1),(29,1),(89,1)]) ⟨prime_2,prime_3,prime_5,prime_17,prime_29,prime_89⟩ (by decide +kernel)
private theorem prime_1329953 : Nat.Prime 1329953 :=
  row_sound (p:=1329953) (a:=3) (fs:=[(2,5),(13,1),(23,1),(139,1)]) ⟨prime_2,prime_13,prime_23,prime_139⟩ (by decide +kernel)
private theorem prime_1368847 : Nat.Prime 1368847 :=
  row_sound (p:=1368847) (a:=3) (fs:=[(2,1),(3,3),(25349,1)]) ⟨prime_2,prime_3,prime_25349⟩ (by decide +kernel)
private theorem prime_1437301 : Nat.Prime 1437301 :=
  row_sound (p:=1437301) (a:=2) (fs:=[(2,2),(3,2),(5,2),(1597,1)]) ⟨prime_2,prime_3,prime_5,prime_1597⟩ (by decide +kernel)
private theorem prime_1498027 : Nat.Prime 1498027 :=
  row_sound (p:=1498027) (a:=2) (fs:=[(2,1),(3,1),(249671,1)]) ⟨prime_2,prime_3,prime_249671⟩ (by decide +kernel)
private theorem prime_1505797 : Nat.Prime 1505797 :=
  row_sound (p:=1505797) (a:=2) (fs:=[(2,2),(3,1),(29,1),(4327,1)]) ⟨prime_2,prime_3,prime_29,prime_4327⟩ (by decide +kernel)
private theorem prime_1535381 : Nat.Prime 1535381 :=
  row_sound (p:=1535381) (a:=3) (fs:=[(2,2),(5,1),(7,1),(11,1),(997,1)]) ⟨prime_2,prime_5,prime_7,prime_11,prime_997⟩ (by decide +kernel)
private theorem prime_1547131 : Nat.Prime 1547131 :=
  row_sound (p:=1547131) (a:=11) (fs:=[(2,1),(3,1),(5,1),(13,1),(3967,1)]) ⟨prime_2,prime_3,prime_5,prime_13,prime_3967⟩ (by decide +kernel)
private theorem prime_1558423 : Nat.Prime 1558423 :=
  row_sound (p:=1558423) (a:=3) (fs:=[(2,1),(3,2),(86579,1)]) ⟨prime_2,prime_3,prime_86579⟩ (by decide +kernel)
private theorem prime_1560673 : Nat.Prime 1560673 :=
  row_sound (p:=1560673) (a:=5) (fs:=[(2,5),(3,2),(5419,1)]) ⟨prime_2,prime_3,prime_5419⟩ (by decide +kernel)
private theorem prime_1579037 : Nat.Prime 1579037 :=
  row_sound (p:=1579037) (a:=2) (fs:=[(2,2),(394759,1)]) ⟨prime_2,prime_394759⟩ (by decide +kernel)
private theorem prime_1596851 : Nat.Prime 1596851 :=
  row_sound (p:=1596851) (a:=2) (fs:=[(2,1),(5,2),(109,1),(293,1)]) ⟨prime_2,prime_5,prime_109,prime_293⟩ (by decide +kernel)
private theorem prime_1623029 : Nat.Prime 1623029 :=
  row_sound (p:=1623029) (a:=2) (fs:=[(2,2),(11,1),(36887,1)]) ⟨prime_2,prime_11,prime_36887⟩ (by decide +kernel)
private theorem prime_1628591 : Nat.Prime 1628591 :=
  row_sound (p:=1628591) (a:=19) (fs:=[(2,1),(5,1),(162859,1)]) ⟨prime_2,prime_5,prime_162859⟩ (by decide +kernel)
private theorem prime_1638487 : Nat.Prime 1638487 :=
  row_sound (p:=1638487) (a:=3) (fs:=[(2,1),(3,2),(227,1),(401,1)]) ⟨prime_2,prime_3,prime_227,prime_401⟩ (by decide +kernel)
private theorem prime_1656169 : Nat.Prime 1656169 :=
  row_sound (p:=1656169) (a:=19) (fs:=[(2,3),(3,1),(151,1),(457,1)]) ⟨prime_2,prime_3,prime_151,prime_457⟩ (by decide +kernel)
private theorem prime_1665263 : Nat.Prime 1665263 :=
  row_sound (p:=1665263) (a:=5) (fs:=[(2,1),(832631,1)]) ⟨prime_2,prime_832631⟩ (by decide +kernel)
private theorem prime_1683589 : Nat.Prime 1683589 :=
  row_sound (p:=1683589) (a:=2) (fs:=[(2,2),(3,1),(307,1),(457,1)]) ⟨prime_2,prime_3,prime_307,prime_457⟩ (by decide +kernel)
private theorem prime_1775017 : Nat.Prime 1775017 :=
  row_sound (p:=1775017) (a:=5) (fs:=[(2,3),(3,2),(89,1),(277,1)]) ⟨prime_2,prime_3,prime_89,prime_277⟩ (by decide +kernel)
private theorem prime_1818431 : Nat.Prime 1818431 :=
  row_sound (p:=1818431) (a:=19) (fs:=[(2,1),(5,1),(47,1),(53,1),(73,1)]) ⟨prime_2,prime_5,prime_47,prime_53,prime_73⟩ (by decide +kernel)
private theorem prime_1820573 : Nat.Prime 1820573 :=
  row_sound (p:=1820573) (a:=2) (fs:=[(2,2),(13,1),(157,1),(223,1)]) ⟨prime_2,prime_13,prime_157,prime_223⟩ (by decide +kernel)
private theorem prime_1891333 : Nat.Prime 1891333 :=
  row_sound (p:=1891333) (a:=2) (fs:=[(2,2),(3,2),(107,1),(491,1)]) ⟨prime_2,prime_3,prime_107,prime_491⟩ (by decide +kernel)
private theorem prime_1919783 : Nat.Prime 1919783 :=
  row_sound (p:=1919783) (a:=5) (fs:=[(2,1),(37,1),(25943,1)]) ⟨prime_2,prime_37,prime_25943⟩ (by decide +kernel)
private theorem prime_2074643 : Nat.Prime 2074643 :=
  row_sound (p:=2074643) (a:=2) (fs:=[(2,1),(191,1),(5431,1)]) ⟨prime_2,prime_191,prime_5431⟩ (by decide +kernel)
private theorem prime_2075831 : Nat.Prime 2075831 :=
  row_sound (p:=2075831) (a:=17) (fs:=[(2,1),(5,1),(41,1),(61,1),(83,1)]) ⟨prime_2,prime_5,prime_41,prime_61,prime_83⟩ (by decide +kernel)
private theorem prime_2125157 : Nat.Prime 2125157 :=
  row_sound (p:=2125157) (a:=2) (fs:=[(2,2),(11,1),(48299,1)]) ⟨prime_2,prime_11,prime_48299⟩ (by decide +kernel)
private theorem prime_2274593 : Nat.Prime 2274593 :=
  row_sound (p:=2274593) (a:=3) (fs:=[(2,5),(71081,1)]) ⟨prime_2,prime_71081⟩ (by decide +kernel)
private theorem prime_2296517 : Nat.Prime 2296517 :=
  row_sound (p:=2296517) (a:=2) (fs:=[(2,2),(37,1),(59,1),(263,1)]) ⟨prime_2,prime_37,prime_59,prime_263⟩ (by decide +kernel)
private theorem prime_2323379 : Nat.Prime 2323379 :=
  row_sound (p:=2323379) (a:=2) (fs:=[(2,1),(37,1),(31397,1)]) ⟨prime_2,prime_37,prime_31397⟩ (by decide +kernel)
private theorem prime_2361809 : Nat.Prime 2361809 :=
  row_sound (p:=2361809) (a:=3) (fs:=[(2,4),(147613,1)]) ⟨prime_2,prime_147613⟩ (by decide +kernel)
private theorem prime_2467373 : Nat.Prime 2467373 :=
  row_sound (p:=2467373) (a:=2) (fs:=[(2,2),(616843,1)]) ⟨prime_2,prime_616843⟩ (by decide +kernel)
private theorem prime_2522603 : Nat.Prime 2522603 :=
  row_sound (p:=2522603) (a:=2) (fs:=[(2,1),(1261301,1)]) ⟨prime_2,prime_1261301⟩ (by decide +kernel)
private theorem prime_2668427 : Nat.Prime 2668427 :=
  row_sound (p:=2668427) (a:=2) (fs:=[(2,1),(883,1),(1511,1)]) ⟨prime_2,prime_883,prime_1511⟩ (by decide +kernel)
private theorem prime_2749511 : Nat.Prime 2749511 :=
  row_sound (p:=2749511) (a:=7) (fs:=[(2,1),(5,1),(274951,1)]) ⟨prime_2,prime_5,prime_274951⟩ (by decide +kernel)
private theorem prime_2796203 : Nat.Prime 2796203 :=
  row_sound (p:=2796203) (a:=5) (fs:=[(2,1),(23,1),(89,1),(683,1)]) ⟨prime_2,prime_23,prime_89,prime_683⟩ (by decide +kernel)
private theorem prime_2796373 : Nat.Prime 2796373 :=
  row_sound (p:=2796373) (a:=2) (fs:=[(2,2),(3,2),(173,1),(449,1)]) ⟨prime_2,prime_3,prime_173,prime_449⟩ (by decide +kernel)
private theorem prime_2805353 : Nat.Prime 2805353 :=
  row_sound (p:=2805353) (a:=3) (fs:=[(2,3),(11,1),(71,1),(449,1)]) ⟨prime_2,prime_11,prime_71,prime_449⟩ (by decide +kernel)
private theorem prime_2847167 : Nat.Prime 2847167 :=
  row_sound (p:=2847167) (a:=5) (fs:=[(2,1),(7,1),(47,1),(4327,1)]) ⟨prime_2,prime_7,prime_47,prime_4327⟩ (by decide +kernel)
private theorem prime_2905459 : Nat.Prime 2905459 :=
  row_sound (p:=2905459) (a:=2) (fs:=[(2,1),(3,1),(484243,1)]) ⟨prime_2,prime_3,prime_484243⟩ (by decide +kernel)
private theorem prime_2992267 : Nat.Prime 2992267 :=
  row_sound (p:=2992267) (a:=2) (fs:=[(2,1),(3,2),(166237,1)]) ⟨prime_2,prime_3,prime_166237⟩ (by decide +kernel)
private theorem prime_3042107 : Nat.Prime 3042107 :=
  row_sound (p:=3042107) (a:=2) (fs:=[(2,1),(281,1),(5413,1)]) ⟨prime_2,prime_281,prime_5413⟩ (by decide +kernel)
private theorem prime_3270697 : Nat.Prime 3270697 :=
  row_sound (p:=3270697) (a:=7) (fs:=[(2,3),(3,1),(11,1),(13,1),(953,1)]) ⟨prime_2,prime_3,prime_11,prime_13,prime_953⟩ (by decide +kernel)
private theorem prime_3355453 : Nat.Prime 3355453 :=
  row_sound (p:=3355453) (a:=2) (fs:=[(2,2),(3,3),(31069,1)]) ⟨prime_2,prime_3,prime_31069⟩ (by decide +kernel)
private theorem prime_3370457 : Nat.Prime 3370457 :=
  row_sound (p:=3370457) (a:=3) (fs:=[(2,3),(79,1),(5333,1)]) ⟨prime_2,prime_79,prime_5333⟩ (by decide +kernel)
private theorem prime_3441019 : Nat.Prime 3441019 :=
  row_sound (p:=3441019) (a:=7) (fs:=[(2,1),(3,1),(7,1),(81929,1)]) ⟨prime_2,prime_3,prime_7,prime_81929⟩ (by decide +kernel)
private theorem prime_3537559 : Nat.Prime 3537559 :=
  row_sound (p:=3537559) (a:=7) (fs:=[(2,1),(3,2),(149,1),(1319,1)]) ⟨prime_2,prime_3,prime_149,prime_1319⟩ (by decide +kernel)
private theorem prime_3715477 : Nat.Prime 3715477 :=
  row_sound (p:=3715477) (a:=2) (fs:=[(2,2),(3,1),(309623,1)]) ⟨prime_2,prime_3,prime_309623⟩ (by decide +kernel)
private theorem prime_4014877 : Nat.Prime 4014877 :=
  row_sound (p:=4014877) (a:=2) (fs:=[(2,2),(3,1),(29,1),(83,1),(139,1)]) ⟨prime_2,prime_3,prime_29,prime_83,prime_139⟩ (by decide +kernel)
private theorem prime_4091081 : Nat.Prime 4091081 :=
  row_sound (p:=4091081) (a:=3) (fs:=[(2,3),(5,1),(7,1),(19,1),(769,1)]) ⟨prime_2,prime_5,prime_7,prime_19,prime_769⟩ (by decide +kernel)
private theorem prime_4149287 : Nat.Prime 4149287 :=
  row_sound (p:=4149287) (a:=5) (fs:=[(2,1),(2074643,1)]) ⟨prime_2,prime_2074643⟩ (by decide +kernel)
private theorem prime_4151663 : Nat.Prime 4151663 :=
  row_sound (p:=4151663) (a:=5) (fs:=[(2,1),(2075831,1)]) ⟨prime_2,prime_2075831⟩ (by decide +kernel)
private theorem prime_4167257 : Nat.Prime 4167257 :=
  row_sound (p:=4167257) (a:=3) (fs:=[(2,3),(193,1),(2699,1)]) ⟨prime_2,prime_193,prime_2699⟩ (by decide +kernel)
private theorem prime_4306811 : Nat.Prime 4306811 :=
  row_sound (p:=4306811) (a:=2) (fs:=[(2,1),(5,1),(599,1),(719,1)]) ⟨prime_2,prime_5,prime_599,prime_719⟩ (by decide +kernel)
private theorem prime_4327489 : Nat.Prime 4327489 :=
  row_sound (p:=4327489) (a:=7) (fs:=[(2,6),(3,2),(11,1),(683,1)]) ⟨prime_2,prime_3,prime_11,prime_683⟩ (by decide +kernel)
private theorem prime_4370273 : Nat.Prime 4370273 :=
  row_sound (p:=4370273) (a:=3) (fs:=[(2,5),(41,1),(3331,1)]) ⟨prime_2,prime_41,prime_3331⟩ (by decide +kernel)
private theorem prime_4431023 : Nat.Prime 4431023 :=
  row_sound (p:=4431023) (a:=5) (fs:=[(2,1),(1093,1),(2027,1)]) ⟨prime_2,prime_1093,prime_2027⟩ (by decide +kernel)
private theorem prime_4574077 : Nat.Prime 4574077 :=
  row_sound (p:=4574077) (a:=2) (fs:=[(2,2),(3,1),(13,1),(109,1),(269,1)]) ⟨prime_2,prime_3,prime_13,prime_109,prime_269⟩ (by decide +kernel)
private theorem prime_4708811 : Nat.Prime 4708811 :=
  row_sound (p:=4708811) (a:=2) (fs:=[(2,1),(5,1),(470881,1)]) ⟨prime_2,prime_5,prime_470881⟩ (by decide +kernel)
private theorem prime_4746617 : Nat.Prime 4746617 :=
  row_sound (p:=4746617) (a:=3) (fs:=[(2,3),(7,1),(84761,1)]) ⟨prime_2,prime_7,prime_84761⟩ (by decide +kernel)
private theorem prime_5004217 : Nat.Prime 5004217 :=
  row_sound (p:=5004217) (a:=10) (fs:=[(2,3),(3,2),(7,1),(9929,1)]) ⟨prime_2,prime_3,prime_7,prime_9929⟩ (by decide +kernel)
private theorem prime_5085881 : Nat.Prime 5085881 :=
  row_sound (p:=5085881) (a:=6) (fs:=[(2,3),(5,1),(53,1),(2399,1)]) ⟨prime_2,prime_5,prime_53,prime_2399⟩ (by decide +kernel)
private theorem prime_5162221 : Nat.Prime 5162221 :=
  row_sound (p:=5162221) (a:=2) (fs:=[(2,2),(3,2),(5,1),(7,1),(17,1),(241,1)]) ⟨prime_2,prime_3,prime_5,prime_7,prime_17,prime_241⟩ (by decide +kernel)
private theorem prime_5170553 : Nat.Prime 5170553 :=
  row_sound (p:=5170553) (a:=3) (fs:=[(2,3),(31,1),(20849,1)]) ⟨prime_2,prime_31,prime_20849⟩ (by decide +kernel)
private theorem prime_5343157 : Nat.Prime 5343157 :=
  row_sound (p:=5343157) (a:=2) (fs:=[(2,2),(3,2),(7,2),(13,1),(233,1)]) ⟨prime_2,prime_3,prime_7,prime_13,prime_233⟩ (by decide +kernel)
private theorem prime_5437567 : Nat.Prime 5437567 :=
  row_sound (p:=5437567) (a:=3) (fs:=[(2,1),(3,2),(269,1),(1123,1)]) ⟨prime_2,prime_3,prime_269,prime_1123⟩ (by decide +kernel)
private theorem prime_5493211 : Nat.Prime 5493211 :=
  row_sound (p:=5493211) (a:=10) (fs:=[(2,1),(3,1),(5,1),(17,1),(10771,1)]) ⟨prime_2,prime_3,prime_5,prime_17,prime_10771⟩ (by decide +kernel)
private theorem prime_5499023 : Nat.Prime 5499023 :=
  row_sound (p:=5499023) (a:=5) (fs:=[(2,1),(2749511,1)]) ⟨prime_2,prime_2749511⟩ (by decide +kernel)
private theorem prime_5569957 : Nat.Prime 5569957 :=
  row_sound (p:=5569957) (a:=2) (fs:=[(2,2),(3,2),(7,1),(23,1),(31,2)]) ⟨prime_2,prime_3,prime_7,prime_23,prime_31⟩ (by decide +kernel)
private theorem prime_5592407 : Nat.Prime 5592407 :=
  row_sound (p:=5592407) (a:=5) (fs:=[(2,1),(2796203,1)]) ⟨prime_2,prime_2796203⟩ (by decide +kernel)
private theorem prime_5751989 : Nat.Prime 5751989 :=
  row_sound (p:=5751989) (a:=2) (fs:=[(2,2),(11,1),(31,1),(4217,1)]) ⟨prime_2,prime_11,prime_31,prime_4217⟩ (by decide +kernel)
private theorem prime_5796811 : Nat.Prime 5796811 :=
  row_sound (p:=5796811) (a:=2) (fs:=[(2,1),(3,2),(5,1),(29,1),(2221,1)]) ⟨prime_2,prime_3,prime_5,prime_29,prime_2221⟩ (by decide +kernel)
private theorem prime_5849099 : Nat.Prime 5849099 :=
  row_sound (p:=5849099) (a:=2) (fs:=[(2,1),(1499,1),(1951,1)]) ⟨prime_2,prime_1499,prime_1951⟩ (by decide +kernel)
private theorem prime_5919737 : Nat.Prime 5919737 :=
  row_sound (p:=5919737) (a:=3) (fs:=[(2,3),(739967,1)]) ⟨prime_2,prime_739967⟩ (by decide +kernel)
private theorem prime_6177181 : Nat.Prime 6177181 :=
  row_sound (p:=6177181) (a:=7) (fs:=[(2,2),(3,1),(5,1),(102953,1)]) ⟨prime_2,prime_3,prime_5,prime_102953⟩ (by decide +kernel)
private theorem prime_6222551 : Nat.Prime 6222551 :=
  row_sound (p:=6222551) (a:=11) (fs:=[(2,1),(5,2),(97,1),(1283,1)]) ⟨prime_2,prime_5,prime_97,prime_1283⟩ (by decide +kernel)
private theorem prime_6474361 : Nat.Prime 6474361 :=
  row_sound (p:=6474361) (a:=14) (fs:=[(2,3),(3,1),(5,1),(163,1),(331,1)]) ⟨prime_2,prime_3,prime_5,prime_163,prime_331⟩ (by decide +kernel)
private theorem prime_6593929 : Nat.Prime 6593929 :=
  row_sound (p:=6593929) (a:=7) (fs:=[(2,3),(3,1),(11,1),(24977,1)]) ⟨prime_2,prime_3,prime_11,prime_24977⟩ (by decide +kernel)
private theorem prime_6648023 : Nat.Prime 6648023 :=
  row_sound (p:=6648023) (a:=5) (fs:=[(2,1),(101,1),(32911,1)]) ⟨prime_2,prime_101,prime_32911⟩ (by decide +kernel)
private theorem prime_6899749 : Nat.Prime 6899749 :=
  row_sound (p:=6899749) (a:=2) (fs:=[(2,2),(3,1),(347,1),(1657,1)]) ⟨prime_2,prime_3,prime_347,prime_1657⟩ (by decide +kernel)
private theorem prime_7000429 : Nat.Prime 7000429 :=
  row_sound (p:=7000429) (a:=2) (fs:=[(2,2),(3,1),(67,1),(8707,1)]) ⟨prime_2,prime_3,prime_67,prime_8707⟩ (by decide +kernel)
private theorem prime_7064111 : Nat.Prime 7064111 :=
  row_sound (p:=7064111) (a:=13) (fs:=[(2,1),(5,1),(29,1),(24359,1)]) ⟨prime_2,prime_5,prime_29,prime_24359⟩ (by decide +kernel)
private theorem prime_7895179 : Nat.Prime 7895179 :=
  row_sound (p:=7895179) (a:=2) (fs:=[(2,1),(3,3),(293,1),(499,1)]) ⟨prime_2,prime_3,prime_293,prime_499⟩ (by decide +kernel)
private theorem prime_8009569 : Nat.Prime 8009569 :=
  row_sound (p:=8009569) (a:=22) (fs:=[(2,5),(3,2),(7,1),(29,1),(137,1)]) ⟨prime_2,prime_3,prime_7,prime_29,prime_137⟩ (by decide +kernel)
private theorem prime_8059171 : Nat.Prime 8059171 :=
  row_sound (p:=8059171) (a:=10) (fs:=[(2,1),(3,1),(5,1),(7,1),(38377,1)]) ⟨prime_2,prime_3,prime_5,prime_7,prime_38377⟩ (by decide +kernel)
private theorem prime_8181881 : Nat.Prime 8181881 :=
  row_sound (p:=8181881) (a:=3) (fs:=[(2,3),(5,1),(7,1),(29221,1)]) ⟨prime_2,prime_5,prime_7,prime_29221⟩ (by decide +kernel)
private theorem prime_8209217 : Nat.Prime 8209217 :=
  row_sound (p:=8209217) (a:=3) (fs:=[(2,6),(19,1),(43,1),(157,1)]) ⟨prime_2,prime_19,prime_43,prime_157⟩ (by decide +kernel)
private theorem prime_8439043 : Nat.Prime 8439043 :=
  row_sound (p:=8439043) (a:=2) (fs:=[(2,1),(3,1),(823,1),(1709,1)]) ⟨prime_2,prime_3,prime_823,prime_1709⟩ (by decide +kernel)
private theorem prime_9241549 : Nat.Prime 9241549 :=
  row_sound (p:=9241549) (a:=2) (fs:=[(2,2),(3,1),(770129,1)]) ⟨prime_2,prime_3,prime_770129⟩ (by decide +kernel)
private theorem prime_9581129 : Nat.Prime 9581129 :=
  row_sound (p:=9581129) (a:=3) (fs:=[(2,3),(53,1),(59,1),(383,1)]) ⟨prime_2,prime_53,prime_59,prime_383⟩ (by decide +kernel)
private theorem prime_10646891 : Nat.Prime 10646891 :=
  row_sound (p:=10646891) (a:=2) (fs:=[(2,1),(5,1),(1064689,1)]) ⟨prime_2,prime_5,prime_1064689⟩ (by decide +kernel)
private theorem prime_10660291 : Nat.Prime 10660291 :=
  row_sound (p:=10660291) (a:=2) (fs:=[(2,1),(3,1),(5,1),(355343,1)]) ⟨prime_2,prime_3,prime_5,prime_355343⟩ (by decide +kernel)
private theorem prime_10922339 : Nat.Prime 10922339 :=
  row_sound (p:=10922339) (a:=2) (fs:=[(2,1),(7,1),(331,1),(2357,1)]) ⟨prime_2,prime_7,prime_331,prime_2357⟩ (by decide +kernel)
private theorem prime_11121959 : Nat.Prime 11121959 :=
  row_sound (p:=11121959) (a:=7) (fs:=[(2,1),(443,1),(12553,1)]) ⟨prime_2,prime_443,prime_12553⟩ (by decide +kernel)
private theorem prime_11507543 : Nat.Prime 11507543 :=
  row_sound (p:=11507543) (a:=5) (fs:=[(2,1),(647,1),(8893,1)]) ⟨prime_2,prime_647,prime_8893⟩ (by decide +kernel)
private theorem prime_12779621 : Nat.Prime 12779621 :=
  row_sound (p:=12779621) (a:=3) (fs:=[(2,2),(5,1),(7,1),(91283,1)]) ⟨prime_2,prime_5,prime_7,prime_91283⟩ (by decide +kernel)
private theorem prime_12782639 : Nat.Prime 12782639 :=
  row_sound (p:=12782639) (a:=7) (fs:=[(2,1),(11,1),(581029,1)]) ⟨prime_2,prime_11,prime_581029⟩ (by decide +kernel)
private theorem prime_13277689 : Nat.Prime 13277689 :=
  row_sound (p:=13277689) (a:=7) (fs:=[(2,3),(3,1),(47,1),(79,1),(149,1)]) ⟨prime_2,prime_3,prime_47,prime_79,prime_149⟩ (by decide +kernel)
private theorem prime_13286983 : Nat.Prime 13286983 :=
  row_sound (p:=13286983) (a:=5) (fs:=[(2,1),(3,1),(379,1),(5843,1)]) ⟨prime_2,prime_3,prime_379,prime_5843⟩ (by decide +kernel)
private theorem prime_13421813 : Nat.Prime 13421813 :=
  row_sound (p:=13421813) (a:=2) (fs:=[(2,2),(3355453,1)]) ⟨prime_2,prime_3355453⟩ (by decide +kernel)
private theorem prime_13472933 : Nat.Prime 13472933 :=
  row_sound (p:=13472933) (a:=2) (fs:=[(2,2),(11,1),(43,1),(7121,1)]) ⟨prime_2,prime_11,prime_43,prime_7121⟩ (by decide +kernel)
private theorem prime_14128181 : Nat.Prime 14128181 :=
  row_sound (p:=14128181) (a:=3) (fs:=[(2,2),(5,1),(11,1),(149,1),(431,1)]) ⟨prime_2,prime_5,prime_11,prime_149,prime_431⟩ (by decide +kernel)
private theorem prime_14441639 : Nat.Prime 14441639 :=
  row_sound (p:=14441639) (a:=7) (fs:=[(2,1),(1877,1),(3847,1)]) ⟨prime_2,prime_1877,prime_3847⟩ (by decide +kernel)
private theorem prime_15177049 : Nat.Prime 15177049 :=
  row_sound (p:=15177049) (a:=11) (fs:=[(2,3),(3,1),(19,1),(83,1),(401,1)]) ⟨prime_2,prime_3,prime_19,prime_83,prime_401⟩ (by decide +kernel)
private theorem prime_15498493 : Nat.Prime 15498493 :=
  row_sound (p:=15498493) (a:=2) (fs:=[(2,2),(3,1),(17,2),(41,1),(109,1)]) ⟨prime_2,prime_3,prime_17,prime_41,prime_109⟩ (by decide +kernel)
private theorem prime_17297083 : Nat.Prime 17297083 :=
  row_sound (p:=17297083) (a:=2) (fs:=[(2,1),(3,2),(11,1),(87359,1)]) ⟨prime_2,prime_3,prime_11,prime_87359⟩ (by decide +kernel)
private theorem prime_19097699 : Nat.Prime 19097699 :=
  row_sound (p:=19097699) (a:=2) (fs:=[(2,1),(17,2),(19,1),(37,1),(47,1)]) ⟨prime_2,prime_17,prime_19,prime_37,prime_47⟩ (by decide +kernel)
private theorem prime_20355047 : Nat.Prime 20355047 :=
  row_sound (p:=20355047) (a:=5) (fs:=[(2,1),(23,1),(442501,1)]) ⟨prime_2,prime_23,prime_442501⟩ (by decide +kernel)
private theorem prime_20689411 : Nat.Prime 20689411 :=
  row_sound (p:=20689411) (a:=3) (fs:=[(2,1),(3,1),(5,1),(7,1),(83,1),(1187,1)]) ⟨prime_2,prime_3,prime_5,prime_7,prime_83,prime_1187⟩ (by decide +kernel)
private theorem prime_21844679 : Nat.Prime 21844679 :=
  row_sound (p:=21844679) (a:=31) (fs:=[(2,1),(10922339,1)]) ⟨prime_2,prime_10922339⟩ (by decide +kernel)
private theorem prime_23570249 : Nat.Prime 23570249 :=
  row_sound (p:=23570249) (a:=3) (fs:=[(2,3),(13,1),(226637,1)]) ⟨prime_2,prime_13,prime_226637⟩ (by decide +kernel)
private theorem prime_23627537 : Nat.Prime 23627537 :=
  row_sound (p:=23627537) (a:=3) (fs:=[(2,4),(101,1),(14621,1)]) ⟨prime_2,prime_101,prime_14621⟩ (by decide +kernel)
private theorem prime_23656081 : Nat.Prime 23656081 :=
  row_sound (p:=23656081) (a:=29) (fs:=[(2,4),(3,1),(5,1),(7,1),(14081,1)]) ⟨prime_2,prime_3,prime_5,prime_7,prime_14081⟩ (by decide +kernel)
private theorem prime_26593891 : Nat.Prime 26593891 :=
  row_sound (p:=26593891) (a:=3) (fs:=[(2,1),(3,1),(5,1),(886463,1)]) ⟨prime_2,prime_3,prime_5,prime_886463⟩ (by decide +kernel)
private theorem prime_26711161 : Nat.Prime 26711161 :=
  row_sound (p:=26711161) (a:=58) (fs:=[(2,3),(3,1),(5,1),(7,1),(31799,1)]) ⟨prime_2,prime_3,prime_5,prime_7,prime_31799⟩ (by decide +kernel)
private theorem prime_26843563 : Nat.Prime 26843563 :=
  row_sound (p:=26843563) (a:=2) (fs:=[(2,1),(3,4),(165701,1)]) ⟨prime_2,prime_3,prime_165701⟩ (by decide +kernel)
private theorem prime_26961191 : Nat.Prime 26961191 :=
  row_sound (p:=26961191) (a:=11) (fs:=[(2,1),(5,1),(19,1),(41,1),(3461,1)]) ⟨prime_2,prime_5,prime_19,prime_41,prime_3461⟩ (by decide +kernel)
private theorem prime_27498131 : Nat.Prime 27498131 :=
  row_sound (p:=27498131) (a:=2) (fs:=[(2,1),(5,1),(11,1),(19,1),(59,1),(223,1)]) ⟨prime_2,prime_5,prime_11,prime_19,prime_59,prime_223⟩ (by decide +kernel)
private theorem prime_28395463 : Nat.Prime 28395463 :=
  row_sound (p:=28395463) (a:=3) (fs:=[(2,1),(3,1),(19,1),(83,1),(3001,1)]) ⟨prime_2,prime_3,prime_19,prime_83,prime_3001⟩ (by decide +kernel)
private theorem prime_29492767 : Nat.Prime 29492767 :=
  row_sound (p:=29492767) (a:=3) (fs:=[(2,1),(3,2),(1638487,1)]) ⟨prime_2,prime_3,prime_1638487⟩ (by decide +kernel)
private theorem prime_29752837 : Nat.Prime 29752837 :=
  row_sound (p:=29752837) (a:=2) (fs:=[(2,2),(3,1),(541,1),(4583,1)]) ⟨prime_2,prime_3,prime_541,prime_4583⟩ (by decide +kernel)
private theorem prime_30875629 : Nat.Prime 30875629 :=
  row_sound (p:=30875629) (a:=6) (fs:=[(2,2),(3,1),(7,1),(31,1),(71,1),(167,1)]) ⟨prime_2,prime_3,prime_7,prime_31,prime_71,prime_167⟩ (by decide +kernel)
private theorem prime_31374481 : Nat.Prime 31374481 :=
  row_sound (p:=31374481) (a:=11) (fs:=[(2,4),(3,1),(5,1),(31,1),(4217,1)]) ⟨prime_2,prime_3,prime_5,prime_31,prime_4217⟩ (by decide +kernel)
private theorem prime_31754189 : Nat.Prime 31754189 :=
  row_sound (p:=31754189) (a:=2) (fs:=[(2,2),(29,1),(457,1),(599,1)]) ⟨prime_2,prime_29,prime_457,prime_599⟩ (by decide +kernel)
private theorem prime_32005657 : Nat.Prime 32005657 :=
  row_sound (p:=32005657) (a:=7) (fs:=[(2,3),(3,2),(444523,1)]) ⟨prime_2,prime_3,prime_444523⟩ (by decide +kernel)
private theorem prime_32852329 : Nat.Prime 32852329 :=
  row_sound (p:=32852329) (a:=19) (fs:=[(2,3),(3,1),(1368847,1)]) ⟨prime_2,prime_3,prime_1368847⟩ (by decide +kernel)
private theorem prime_33219341 : Nat.Prime 33219341 :=
  row_sound (p:=33219341) (a:=2) (fs:=[(2,2),(5,1),(7,1),(11,2),(37,1),(53,1)]) ⟨prime_2,prime_5,prime_7,prime_11,prime_37,prime_53⟩ (by decide +kernel)
private theorem prime_33277187 : Nat.Prime 33277187 :=
  row_sound (p:=33277187) (a:=2) (fs:=[(2,1),(449,1),(37057,1)]) ⟨prime_2,prime_449,prime_37057⟩ (by decide +kernel)
private theorem prime_34698017 : Nat.Prime 34698017 :=
  row_sound (p:=34698017) (a:=3) (fs:=[(2,5),(1084313,1)]) ⟨prime_2,prime_1084313⟩ (by decide +kernel)
private theorem prime_34982137 : Nat.Prime 34982137 :=
  row_sound (p:=34982137) (a:=5) (fs:=[(2,3),(3,2),(7,1),(31,1),(2239,1)]) ⟨prime_2,prime_3,prime_7,prime_31,prime_2239⟩ (by decide +kernel)
private theorem prime_35520281 : Nat.Prime 35520281 :=
  row_sound (p:=35520281) (a:=3) (fs:=[(2,3),(5,1),(23,1),(38609,1)]) ⟨prime_2,prime_5,prime_23,prime_38609⟩ (by decide +kernel)
private theorem prime_35534927 : Nat.Prime 35534927 :=
  row_sound (p:=35534927) (a:=5) (fs:=[(2,1),(7,1),(421,1),(6029,1)]) ⟨prime_2,prime_7,prime_421,prime_6029⟩ (by decide +kernel)
private theorem prime_39623399 : Nat.Prime 39623399 :=
  row_sound (p:=39623399) (a:=7) (fs:=[(2,1),(19,1),(67,1),(79,1),(197,1)]) ⟨prime_2,prime_19,prime_67,prime_79,prime_197⟩ (by decide +kernel)
private theorem prime_40597789 : Nat.Prime 40597789 :=
  row_sound (p:=40597789) (a:=14) (fs:=[(2,2),(3,1),(7,1),(11,1),(53,1),(829,1)]) ⟨prime_2,prime_3,prime_7,prime_11,prime_53,prime_829⟩ (by decide +kernel)
private theorem prime_40679593 : Nat.Prime 40679593 :=
  row_sound (p:=40679593) (a:=7) (fs:=[(2,3),(3,1),(71,1),(23873,1)]) ⟨prime_2,prime_3,prime_71,prime_23873⟩ (by decide +kernel)
private theorem prime_41413039 : Nat.Prime 41413039 :=
  row_sound (p:=41413039) (a:=15) (fs:=[(2,1),(3,1),(349,1),(19777,1)]) ⟨prime_2,prime_3,prime_349,prime_19777⟩ (by decide +kernel)
private theorem prime_42141377 : Nat.Prime 42141377 :=
  row_sound (p:=42141377) (a:=3) (fs:=[(2,6),(43,1),(15313,1)]) ⟨prime_2,prime_43,prime_15313⟩ (by decide +kernel)
private theorem prime_42589549 : Nat.Prime 42589549 :=
  row_sound (p:=42589549) (a:=2) (fs:=[(2,2),(3,2),(607,1),(1949,1)]) ⟨prime_2,prime_3,prime_607,prime_1949⟩ (by decide +kernel)
private theorem prime_44739313 : Nat.Prime 44739313 :=
  row_sound (p:=44739313) (a:=5) (fs:=[(2,4),(3,1),(521,1),(1789,1)]) ⟨prime_2,prime_3,prime_521,prime_1789⟩ (by decide +kernel)
private theorem prime_44739361 : Nat.Prime 44739361 :=
  row_sound (p:=44739361) (a:=22) (fs:=[(2,5),(3,2),(5,1),(31069,1)]) ⟨prime_2,prime_3,prime_5,prime_31069⟩ (by decide +kernel)
private theorem prime_47384569 : Nat.Prime 47384569 :=
  row_sound (p:=47384569) (a:=17) (fs:=[(2,3),(3,3),(7,2),(11,2),(37,1)]) ⟨prime_2,prime_3,prime_7,prime_11,prime_37⟩ (by decide +kernel)
private theorem prime_52596787 : Nat.Prime 52596787 :=
  row_sound (p:=52596787) (a:=5) (fs:=[(2,1),(3,1),(11,1),(796921,1)]) ⟨prime_2,prime_3,prime_11,prime_796921⟩ (by decide +kernel)
private theorem prime_52954753 : Nat.Prime 52954753 :=
  row_sound (p:=52954753) (a:=5) (fs:=[(2,7),(3,1),(239,1),(577,1)]) ⟨prime_2,prime_3,prime_239,prime_577⟩ (by decide +kernel)
private theorem prime_53782051 : Nat.Prime 53782051 :=
  row_sound (p:=53782051) (a:=2) (fs:=[(2,1),(3,1),(5,2),(7,1),(17,1),(23,1),(131,1)]) ⟨prime_2,prime_3,prime_5,prime_7,prime_17,prime_23,prime_131⟩ (by decide +kernel)
private theorem prime_55389167 : Nat.Prime 55389167 :=
  row_sound (p:=55389167) (a:=5) (fs:=[(2,1),(7,1),(1069,1),(3701,1)]) ⟨prime_2,prime_7,prime_1069,prime_3701⟩ (by decide +kernel)
private theorem prime_56028659 : Nat.Prime 56028659 :=
  row_sound (p:=56028659) (a:=2) (fs:=[(2,1),(7,2),(571721,1)]) ⟨prime_2,prime_7,prime_571721⟩ (by decide +kernel)
private theorem prime_57324313 : Nat.Prime 57324313 :=
  row_sound (p:=57324313) (a:=5) (fs:=[(2,3),(3,2),(796171,1)]) ⟨prime_2,prime_3,prime_796171⟩ (by decide +kernel)
private theorem prime_58123283 : Nat.Prime 58123283 :=
  row_sound (p:=58123283) (a:=2) (fs:=[(2,1),(7,1),(4151663,1)]) ⟨prime_2,prime_7,prime_4151663⟩ (by decide +kernel)
private theorem prime_66042139 : Nat.Prime 66042139 :=
  row_sound (p:=66042139) (a:=2) (fs:=[(2,1),(3,1),(19,1),(61,1),(9497,1)]) ⟨prime_2,prime_3,prime_19,prime_61,prime_9497⟩ (by decide +kernel)
private theorem prime_70218679 : Nat.Prime 70218679 :=
  row_sound (p:=70218679) (a:=3) (fs:=[(2,1),(3,1),(23,1),(239,1),(2129,1)]) ⟨prime_2,prime_3,prime_23,prime_239,prime_2129⟩ (by decide +kernel)
private theorem prime_73943437 : Nat.Prime 73943437 :=
  row_sound (p:=73943437) (a:=5) (fs:=[(2,2),(3,1),(7,1),(23,1),(38273,1)]) ⟨prime_2,prime_3,prime_7,prime_23,prime_38273⟩ (by decide +kernel)
private theorem prime_76663781 : Nat.Prime 76663781 :=
  row_sound (p:=76663781) (a:=2) (fs:=[(2,2),(5,1),(83,1),(46183,1)]) ⟨prime_2,prime_5,prime_83,prime_46183⟩ (by decide +kernel)
private theorem prime_79127149 : Nat.Prime 79127149 :=
  row_sound (p:=79127149) (a:=2) (fs:=[(2,2),(3,1),(6593929,1)]) ⟨prime_2,prime_3,prime_6593929⟩ (by decide +kernel)
private theorem prime_81969469 : Nat.Prime 81969469 :=
  row_sound (p:=81969469) (a:=6) (fs:=[(2,2),(3,1),(7,1),(975827,1)]) ⟨prime_2,prime_3,prime_7,prime_975827⟩ (by decide +kernel)
private theorem prime_82333387 : Nat.Prime 82333387 :=
  row_sound (p:=82333387) (a:=2) (fs:=[(2,1),(3,2),(4574077,1)]) ⟨prime_2,prime_3,prime_4574077⟩ (by decide +kernel)
private theorem prime_84005149 : Nat.Prime 84005149 :=
  row_sound (p:=84005149) (a:=2) (fs:=[(2,2),(3,1),(7000429,1)]) ⟨prime_2,prime_3,prime_7000429⟩ (by decide +kernel)
private theorem prime_84295201 : Nat.Prime 84295201 :=
  row_sound (p:=84295201) (a:=29) (fs:=[(2,5),(3,1),(5,2),(11,1),(31,1),(103,1)]) ⟨prime_2,prime_3,prime_5,prime_11,prime_31,prime_103⟩ (by decide +kernel)
private theorem prime_98181059 : Nat.Prime 98181059 :=
  row_sound (p:=98181059) (a:=2) (fs:=[(2,1),(73,1),(672473,1)]) ⟨prime_2,prime_73,prime_672473⟩ (by decide +kernel)
private theorem prime_100084993 : Nat.Prime 100084993 :=
  row_sound (p:=100084993) (a:=10) (fs:=[(2,8),(3,1),(7,1),(18617,1)]) ⟨prime_2,prime_3,prime_7,prime_18617⟩ (by decide +kernel)
private theorem prime_104128993 : Nat.Prime 104128993 :=
  row_sound (p:=104128993) (a:=5) (fs:=[(2,5),(3,2),(11,1),(32869,1)]) ⟨prime_2,prime_3,prime_11,prime_32869⟩ (by decide +kernel)
private theorem prime_110824667 : Nat.Prime 110824667 :=
  row_sound (p:=110824667) (a:=2) (fs:=[(2,1),(17,1),(1429,1),(2281,1)]) ⟨prime_2,prime_17,prime_1429,prime_2281⟩ (by decide +kernel)
private theorem prime_120379381 : Nat.Prime 120379381 :=
  row_sound (p:=120379381) (a:=2) (fs:=[(2,2),(3,1),(5,1),(11,1),(17,1),(10729,1)]) ⟨prime_2,prime_3,prime_5,prime_11,prime_17,prime_10729⟩ (by decide +kernel)
private theorem prime_145918559 : Nat.Prime 145918559 :=
  row_sound (p:=145918559) (a:=13) (fs:=[(2,1),(6301,1),(11579,1)]) ⟨prime_2,prime_6301,prime_11579⟩ (by decide +kernel)
private theorem prime_154634797 : Nat.Prime 154634797 :=
  row_sound (p:=154634797) (a:=5) (fs:=[(2,2),(3,2),(23,1),(186757,1)]) ⟨prime_2,prime_3,prime_23,prime_186757⟩ (by decide +kernel)
private theorem prime_162908923 : Nat.Prime 162908923 :=
  row_sound (p:=162908923) (a:=2) (fs:=[(2,1),(3,1),(11,1),(1193,1),(2069,1)]) ⟨prime_2,prime_3,prime_11,prime_1193,prime_2069⟩ (by decide +kernel)
private theorem prime_185579761 : Nat.Prime 185579761 :=
  row_sound (p:=185579761) (a:=21) (fs:=[(2,4),(3,1),(5,1),(773249,1)]) ⟨prime_2,prime_3,prime_5,prime_773249⟩ (by decide +kernel)
private theorem prime_186026803 : Nat.Prime 186026803 :=
  row_sound (p:=186026803) (a:=2) (fs:=[(2,1),(3,1),(13,1),(389,1),(6131,1)]) ⟨prime_2,prime_3,prime_13,prime_389,prime_6131⟩ (by decide +kernel)
private theorem prime_193352479 : Nat.Prime 193352479 :=
  row_sound (p:=193352479) (a:=3) (fs:=[(2,1),(3,1),(11,1),(521,1),(5623,1)]) ⟨prime_2,prime_3,prime_11,prime_521,prime_5623⟩ (by decide +kernel)
private theorem prime_205378183 : Nat.Prime 205378183 :=
  row_sound (p:=205378183) (a:=3) (fs:=[(2,1),(3,2),(19,1),(67,1),(8963,1)]) ⟨prime_2,prime_3,prime_19,prime_67,prime_8963⟩ (by decide +kernel)
private theorem prime_207564997 : Nat.Prime 207564997 :=
  row_sound (p:=207564997) (a:=2) (fs:=[(2,2),(3,1),(17297083,1)]) ⟨prime_2,prime_3,prime_17297083⟩ (by decide +kernel)
private theorem prime_234526403 : Nat.Prime 234526403 :=
  row_sound (p:=234526403) (a:=2) (fs:=[(2,1),(11,1),(10660291,1)]) ⟨prime_2,prime_11,prime_10660291⟩ (by decide +kernel)
private theorem prime_268435459 : Nat.Prime 268435459 :=
  row_sound (p:=268435459) (a:=2) (fs:=[(2,1),(3,4),(19,1),(87211,1)]) ⟨prime_2,prime_3,prime_19,prime_87211⟩ (by decide +kernel)
private theorem prime_268435463 : Nat.Prime 268435463 :=
  row_sound (p:=268435463) (a:=5) (fs:=[(2,1),(4057,1),(33083,1)]) ⟨prime_2,prime_4057,prime_33083⟩ (by decide +kernel)
private theorem prime_268435493 : Nat.Prime 268435493 :=
  row_sound (p:=268435493) (a:=2) (fs:=[(2,2),(13,1),(5162221,1)]) ⟨prime_2,prime_13,prime_5162221⟩ (by decide +kernel)
private theorem prime_268435523 : Nat.Prime 268435523 :=
  row_sound (p:=268435523) (a:=2) (fs:=[(2,1),(71,1),(79,1),(23929,1)]) ⟨prime_2,prime_71,prime_79,prime_23929⟩ (by decide +kernel)
private theorem prime_268435537 : Nat.Prime 268435537 :=
  row_sound (p:=268435537) (a:=7) (fs:=[(2,4),(3,1),(5592407,1)]) ⟨prime_2,prime_3,prime_5592407⟩ (by decide +kernel)
private theorem prime_268435561 : Nat.Prime 268435561 :=
  row_sound (p:=268435561) (a:=37) (fs:=[(2,3),(3,1),(5,1),(179,1),(12497,1)]) ⟨prime_2,prime_3,prime_5,prime_179,prime_12497⟩ (by decide +kernel)
private theorem prime_268435577 : Nat.Prime 268435577 :=
  row_sound (p:=268435577) (a:=3) (fs:=[(2,3),(17,1),(23,1),(85817,1)]) ⟨prime_2,prime_17,prime_23,prime_85817⟩ (by decide +kernel)
private theorem prime_268435579 : Nat.Prime 268435579 :=
  row_sound (p:=268435579) (a:=2) (fs:=[(2,1),(3,1),(101,1),(442963,1)]) ⟨prime_2,prime_3,prime_101,prime_442963⟩ (by decide +kernel)
private theorem prime_268435597 : Nat.Prime 268435597 :=
  row_sound (p:=268435597) (a:=6) (fs:=[(2,2),(3,1),(11,2),(13,1),(14221,1)]) ⟨prime_2,prime_3,prime_11,prime_13,prime_14221⟩ (by decide +kernel)
private theorem prime_268435631 : Nat.Prime 268435631 :=
  row_sound (p:=268435631) (a:=7) (fs:=[(2,1),(5,1),(26843563,1)]) ⟨prime_2,prime_5,prime_26843563⟩ (by decide +kernel)
private theorem prime_268435639 : Nat.Prime 268435639 :=
  row_sound (p:=268435639) (a:=3) (fs:=[(2,1),(3,2),(269,1),(55439,1)]) ⟨prime_2,prime_3,prime_269,prime_55439⟩ (by decide +kernel)
private theorem prime_268435649 : Nat.Prime 268435649 :=
  row_sound (p:=268435649) (a:=6) (fs:=[(2,6),(13,1),(19,1),(16981,1)]) ⟨prime_2,prime_13,prime_19,prime_16981⟩ (by decide +kernel)
private theorem prime_268435669 : Nat.Prime 268435669 :=
  row_sound (p:=268435669) (a:=6) (fs:=[(2,2),(3,1),(23,1),(877,1),(1109,1)]) ⟨prime_2,prime_3,prime_23,prime_877,prime_1109⟩ (by decide +kernel)
private theorem prime_268435697 : Nat.Prime 268435697 :=
  row_sound (p:=268435697) (a:=3) (fs:=[(2,4),(31,1),(541201,1)]) ⟨prime_2,prime_31,prime_541201⟩ (by decide +kernel)
private theorem prime_268435711 : Nat.Prime 268435711 :=
  row_sound (p:=268435711) (a:=3) (fs:=[(2,1),(3,2),(5,1),(1543,1),(1933,1)]) ⟨prime_2,prime_3,prime_5,prime_1543,prime_1933⟩ (by decide +kernel)
private theorem prime_268435723 : Nat.Prime 268435723 :=
  row_sound (p:=268435723) (a:=3) (fs:=[(2,1),(3,1),(59,1),(617,1),(1229,1)]) ⟨prime_2,prime_3,prime_59,prime_617,prime_1229⟩ (by decide +kernel)
private theorem prime_268435747 : Nat.Prime 268435747 :=
  row_sound (p:=268435747) (a:=3) (fs:=[(2,1),(3,2),(17,1),(61,1),(73,1),(197,1)]) ⟨prime_2,prime_3,prime_17,prime_61,prime_73,prime_197⟩ (by decide +kernel)
private theorem prime_268435751 : Nat.Prime 268435751 :=
  row_sound (p:=268435751) (a:=17) (fs:=[(2,1),(5,3),(11,1),(97613,1)]) ⟨prime_2,prime_5,prime_11,prime_97613⟩ (by decide +kernel)
private theorem prime_268435757 : Nat.Prime 268435757 :=
  row_sound (p:=268435757) (a:=2) (fs:=[(2,2),(43,1),(1560673,1)]) ⟨prime_2,prime_43,prime_1560673⟩ (by decide +kernel)
private theorem prime_268435813 : Nat.Prime 268435813 :=
  row_sound (p:=268435813) (a:=6) (fs:=[(2,2),(3,1),(4673,1),(4787,1)]) ⟨prime_2,prime_3,prime_4673,prime_4787⟩ (by decide +kernel)
private theorem prime_268435823 : Nat.Prime 268435823 :=
  row_sound (p:=268435823) (a:=5) (fs:=[(2,1),(107,1),(1254373,1)]) ⟨prime_2,prime_107,prime_1254373⟩ (by decide +kernel)
private theorem prime_268435873 : Nat.Prime 268435873 :=
  row_sound (p:=268435873) (a:=5) (fs:=[(2,5),(3,2),(521,1),(1789,1)]) ⟨prime_2,prime_3,prime_521,prime_1789⟩ (by decide +kernel)
private theorem prime_268435879 : Nat.Prime 268435879 :=
  row_sound (p:=268435879) (a:=3) (fs:=[(2,1),(3,1),(44739313,1)]) ⟨prime_2,prime_3,prime_44739313⟩ (by decide +kernel)
private theorem prime_268435889 : Nat.Prime 268435889 :=
  row_sound (p:=268435889) (a:=3) (fs:=[(2,4),(7,1),(37,1),(211,1),(307,1)]) ⟨prime_2,prime_7,prime_37,prime_211,prime_307⟩ (by decide +kernel)
private theorem prime_268435961 : Nat.Prime 268435961 :=
  row_sound (p:=268435961) (a:=3) (fs:=[(2,3),(5,1),(13,1),(516223,1)]) ⟨prime_2,prime_5,prime_13,prime_516223⟩ (by decide +kernel)
private theorem prime_268435987 : Nat.Prime 268435987 :=
  row_sound (p:=268435987) (a:=2) (fs:=[(2,1),(3,1),(7,1),(13,1),(257,1),(1913,1)]) ⟨prime_2,prime_3,prime_7,prime_13,prime_257,prime_1913⟩ (by decide +kernel)
private theorem prime_268436011 : Nat.Prime 268436011 :=
  row_sound (p:=268436011) (a:=2) (fs:=[(2,1),(3,1),(5,1),(503,1),(17789,1)]) ⟨prime_2,prime_3,prime_5,prime_503,prime_17789⟩ (by decide +kernel)
private theorem prime_268436041 : Nat.Prime 268436041 :=
  row_sound (p:=268436041) (a:=7) (fs:=[(2,3),(3,1),(5,1),(1039,1),(2153,1)]) ⟨prime_2,prime_3,prime_5,prime_1039,prime_2153⟩ (by decide +kernel)
private theorem prime_268436053 : Nat.Prime 268436053 :=
  row_sound (p:=268436053) (a:=2) (fs:=[(2,2),(3,3),(17,1),(293,1),(499,1)]) ⟨prime_2,prime_3,prime_17,prime_293,prime_499⟩ (by decide +kernel)
private theorem prime_268436071 : Nat.Prime 268436071 :=
  row_sound (p:=268436071) (a:=6) (fs:=[(2,1),(3,2),(5,1),(7,1),(426089,1)]) ⟨prime_2,prime_3,prime_5,prime_7,prime_426089⟩ (by decide +kernel)
private theorem prime_268436081 : Nat.Prime 268436081 :=
  row_sound (p:=268436081) (a:=3) (fs:=[(2,4),(5,1),(11,3),(2521,1)]) ⟨prime_2,prime_5,prime_11,prime_2521⟩ (by decide +kernel)
private theorem prime_268436087 : Nat.Prime 268436087 :=
  row_sound (p:=268436087) (a:=5) (fs:=[(2,1),(17,1),(7895179,1)]) ⟨prime_2,prime_17,prime_7895179⟩ (by decide +kernel)
private theorem prime_268436089 : Nat.Prime 268436089 :=
  row_sound (p:=268436089) (a:=7) (fs:=[(2,3),(3,2),(157,1),(23747,1)]) ⟨prime_2,prime_3,prime_157,prime_23747⟩ (by decide +kernel)
private theorem prime_268436141 : Nat.Prime 268436141 :=
  row_sound (p:=268436141) (a:=10) (fs:=[(2,2),(5,1),(7,1),(197,1),(9733,1)]) ⟨prime_2,prime_5,prime_7,prime_197,prime_9733⟩ (by decide +kernel)
private theorem prime_268436167 : Nat.Prime 268436167 :=
  row_sound (p:=268436167) (a:=3) (fs:=[(2,1),(3,1),(44739361,1)]) ⟨prime_2,prime_3,prime_44739361⟩ (by decide +kernel)
private theorem prime_268436177 : Nat.Prime 268436177 :=
  row_sound (p:=268436177) (a:=3) (fs:=[(2,4),(47,1),(269,1),(1327,1)]) ⟨prime_2,prime_47,prime_269,prime_1327⟩ (by decide +kernel)
private theorem prime_268436191 : Nat.Prime 268436191 :=
  row_sound (p:=268436191) (a:=3) (fs:=[(2,1),(3,1),(5,1),(11,1),(813443,1)]) ⟨prime_2,prime_3,prime_5,prime_11,prime_813443⟩ (by decide +kernel)
private theorem prime_268436219 : Nat.Prime 268436219 :=
  row_sound (p:=268436219) (a:=2) (fs:=[(2,1),(19,1),(7064111,1)]) ⟨prime_2,prime_19,prime_7064111⟩ (by decide +kernel)
private theorem prime_268436249 : Nat.Prime 268436249 :=
  row_sound (p:=268436249) (a:=3) (fs:=[(2,3),(97,1),(345923,1)]) ⟨prime_2,prime_97,prime_345923⟩ (by decide +kernel)
private theorem prime_268436261 : Nat.Prime 268436261 :=
  row_sound (p:=268436261) (a:=2) (fs:=[(2,2),(5,1),(13421813,1)]) ⟨prime_2,prime_5,prime_13421813⟩ (by decide +kernel)
private theorem prime_268436263 : Nat.Prime 268436263 :=
  row_sound (p:=268436263) (a:=3) (fs:=[(2,1),(3,1),(109,1),(410453,1)]) ⟨prime_2,prime_3,prime_109,prime_410453⟩ (by decide +kernel)
private theorem prime_268436269 : Nat.Prime 268436269 :=
  row_sound (p:=268436269) (a:=2) (fs:=[(2,2),(3,5),(277,1),(997,1)]) ⟨prime_2,prime_3,prime_277,prime_997⟩ (by decide +kernel)
private theorem prime_268436279 : Nat.Prime 268436279 :=
  row_sound (p:=268436279) (a:=13) (fs:=[(2,1),(11,1),(367,1),(33247,1)]) ⟨prime_2,prime_11,prime_367,prime_33247⟩ (by decide +kernel)
private theorem prime_268436281 : Nat.Prime 268436281 :=
  row_sound (p:=268436281) (a:=41) (fs:=[(2,3),(3,1),(5,1),(7,1),(319567,1)]) ⟨prime_2,prime_3,prime_5,prime_7,prime_319567⟩ (by decide +kernel)
private theorem prime_268436291 : Nat.Prime 268436291 :=
  row_sound (p:=268436291) (a:=6) (fs:=[(2,1),(5,1),(17,1),(1579037,1)]) ⟨prime_2,prime_5,prime_17,prime_1579037⟩ (by decide +kernel)
private theorem prime_268436327 : Nat.Prime 268436327 :=
  row_sound (p:=268436327) (a:=5) (fs:=[(2,1),(6421,1),(20903,1)]) ⟨prime_2,prime_6421,prime_20903⟩ (by decide +kernel)
private theorem prime_268436759 : Nat.Prime 268436759 :=
  row_sound (p:=268436759) (a:=13) (fs:=[(2,1),(41,1),(683,1),(4793,1)]) ⟨prime_2,prime_41,prime_683,prime_4793⟩ (by decide +kernel)
private theorem prime_268437781 : Nat.Prime 268437781 :=
  row_sound (p:=268437781) (a:=2) (fs:=[(2,2),(3,3),(5,1),(13,1),(38239,1)]) ⟨prime_2,prime_3,prime_5,prime_13,prime_38239⟩ (by decide +kernel)
private theorem prime_268439851 : Nat.Prime 268439851 :=
  row_sound (p:=268439851) (a:=7) (fs:=[(2,1),(3,2),(5,2),(7,1),(31,1),(2749,1)]) ⟨prime_2,prime_3,prime_5,prime_7,prime_31,prime_2749⟩ (by decide +kernel)
private theorem prime_268443841 : Nat.Prime 268443841 :=
  row_sound (p:=268443841) (a:=17) (fs:=[(2,6),(3,1),(5,1),(7,1),(43,1),(929,1)]) ⟨prime_2,prime_3,prime_5,prime_7,prime_43,prime_929⟩ (by decide +kernel)
private theorem prime_268451809 : Nat.Prime 268451809 :=
  row_sound (p:=268451809) (a:=7) (fs:=[(2,5),(3,1),(2796373,1)]) ⟨prime_2,prime_3,prime_2796373⟩ (by decide +kernel)
private theorem prime_268467809 : Nat.Prime 268467809 :=
  row_sound (p:=268467809) (a:=3) (fs:=[(2,5),(7,1),(17,1),(70501,1)]) ⟨prime_2,prime_7,prime_17,prime_70501⟩ (by decide +kernel)
private theorem prime_268499681 : Nat.Prime 268499681 :=
  row_sound (p:=268499681) (a:=3) (fs:=[(2,5),(5,1),(31,1),(54133,1)]) ⟨prime_2,prime_5,prime_31,prime_54133⟩ (by decide +kernel)
private theorem prime_268563401 : Nat.Prime 268563401 :=
  row_sound (p:=268563401) (a:=3) (fs:=[(2,3),(5,2),(7,1),(191831,1)]) ⟨prime_2,prime_5,prime_7,prime_191831⟩ (by decide +kernel)
private theorem prime_268690819 : Nat.Prime 268690819 :=
  row_sound (p:=268690819) (a:=3) (fs:=[(2,1),(3,1),(11,1),(19,1),(37,1),(5791,1)]) ⟨prime_2,prime_3,prime_11,prime_19,prime_37,prime_5791⟩ (by decide +kernel)
private theorem prime_268945597 : Nat.Prime 268945597 :=
  row_sound (p:=268945597) (a:=2) (fs:=[(2,2),(3,6),(149,1),(619,1)]) ⟨prime_2,prime_3,prime_149,prime_619⟩ (by decide +kernel)
private theorem prime_269455177 : Nat.Prime 269455177 :=
  row_sound (p:=269455177) (a:=5) (fs:=[(2,3),(3,2),(149,1),(25117,1)]) ⟨prime_2,prime_3,prime_149,prime_25117⟩ (by decide +kernel)
private theorem prime_270474289 : Nat.Prime 270474289 :=
  row_sound (p:=270474289) (a:=11) (fs:=[(2,4),(3,1),(7,1),(804983,1)]) ⟨prime_2,prime_3,prime_7,prime_804983⟩ (by decide +kernel)
private theorem prime_272512501 : Nat.Prime 272512501 :=
  row_sound (p:=272512501) (a:=6) (fs:=[(2,2),(3,1),(5,5),(13,2),(43,1)]) ⟨prime_2,prime_3,prime_5,prime_13,prime_43⟩ (by decide +kernel)
private theorem prime_276588919 : Nat.Prime 276588919 :=
  row_sound (p:=276588919) (a:=3) (fs:=[(2,1),(3,5),(283,1),(2011,1)]) ⟨prime_2,prime_3,prime_283,prime_2011⟩ (by decide +kernel)
private theorem prime_282979913 : Nat.Prime 282979913 :=
  row_sound (p:=282979913) (a:=3) (fs:=[(2,3),(29,1),(131,1),(9311,1)]) ⟨prime_2,prime_29,prime_131,prime_9311⟩ (by decide +kernel)
private theorem prime_284741797 : Nat.Prime 284741797 :=
  row_sound (p:=284741797) (a:=11) (fs:=[(2,2),(3,1),(281,1),(84443,1)]) ⟨prime_2,prime_3,prime_281,prime_84443⟩ (by decide +kernel)
private theorem prime_287840183 : Nat.Prime 287840183 :=
  row_sound (p:=287840183) (a:=5) (fs:=[(2,1),(7,1),(83,1),(247711,1)]) ⟨prime_2,prime_7,prime_83,prime_247711⟩ (by decide +kernel)
private theorem prime_288530479 : Nat.Prime 288530479 :=
  row_sound (p:=288530479) (a:=3) (fs:=[(2,1),(3,3),(5343157,1)]) ⟨prime_2,prime_3,prime_5343157⟩ (by decide +kernel)
private theorem prime_295773749 : Nat.Prime 295773749 :=
  row_sound (p:=295773749) (a:=2) (fs:=[(2,2),(73943437,1)]) ⟨prime_2,prime_73943437⟩ (by decide +kernel)
private theorem prime_301047443 : Nat.Prime 301047443 :=
  row_sound (p:=301047443) (a:=2) (fs:=[(2,1),(577,1),(260873,1)]) ⟨prime_2,prime_577,prime_260873⟩ (by decide +kernel)
private theorem prime_309437039 : Nat.Prime 309437039 :=
  row_sound (p:=309437039) (a:=7) (fs:=[(2,1),(491,1),(315109,1)]) ⟨prime_2,prime_491,prime_315109⟩ (by decide +kernel)
private theorem prime_328471733 : Nat.Prime 328471733 :=
  row_sound (p:=328471733) (a:=2) (fs:=[(2,2),(163,1),(503791,1)]) ⟨prime_2,prime_163,prime_503791⟩ (by decide +kernel)
private theorem prime_333658771 : Nat.Prime 333658771 :=
  row_sound (p:=333658771) (a:=2) (fs:=[(2,1),(3,1),(5,1),(11121959,1)]) ⟨prime_2,prime_3,prime_5,prime_11121959⟩ (by decide +kernel)
private theorem prime_378497297 : Nat.Prime 378497297 :=
  row_sound (p:=378497297) (a:=3) (fs:=[(2,4),(23656081,1)]) ⟨prime_2,prime_23656081⟩ (by decide +kernel)
private theorem prime_380049283 : Nat.Prime 380049283 :=
  row_sound (p:=380049283) (a:=2) (fs:=[(2,1),(3,2),(1031,1),(20479,1)]) ⟨prime_2,prime_3,prime_1031,prime_20479⟩ (by decide +kernel)
private theorem prime_387148511 : Nat.Prime 387148511 :=
  row_sound (p:=387148511) (a:=7) (fs:=[(2,1),(5,1),(7,2),(790099,1)]) ⟨prime_2,prime_5,prime_7,prime_790099⟩ (by decide +kernel)
private theorem prime_398881381 : Nat.Prime 398881381 :=
  row_sound (p:=398881381) (a:=2) (fs:=[(2,2),(3,1),(5,1),(6648023,1)]) ⟨prime_2,prime_3,prime_5,prime_6648023⟩ (by decide +kernel)
private theorem prime_412110191 : Nat.Prime 412110191 :=
  row_sound (p:=412110191) (a:=23) (fs:=[(2,1),(5,1),(19,1),(1069,1),(2029,1)]) ⟨prime_2,prime_5,prime_19,prime_1069,prime_2029⟩ (by decide +kernel)
private theorem prime_418768937 : Nat.Prime 418768937 :=
  row_sound (p:=418768937) (a:=3) (fs:=[(2,3),(2179,1),(24023,1)]) ⟨prime_2,prime_2179,prime_24023⟩ (by decide +kernel)
private theorem prime_431813429 : Nat.Prime 431813429 :=
  row_sound (p:=431813429) (a:=2) (fs:=[(2,2),(157,1),(503,1),(1367,1)]) ⟨prime_2,prime_157,prime_503,prime_1367⟩ (by decide +kernel)
private theorem prime_448229273 : Nat.Prime 448229273 :=
  row_sound (p:=448229273) (a:=3) (fs:=[(2,3),(56028659,1)]) ⟨prime_2,prime_56028659⟩ (by decide +kernel)
private theorem prime_494150141 : Nat.Prime 494150141 :=
  row_sound (p:=494150141) (a:=3) (fs:=[(2,2),(5,1),(11,1),(29,1),(73,1),(1061,1)]) ⟨prime_2,prime_5,prime_11,prime_29,prime_73,prime_1061⟩ (by decide +kernel)
private theorem prime_529326619 : Nat.Prime 529326619 :=
  row_sound (p:=529326619) (a:=3) (fs:=[(2,1),(3,1),(29,1),(3042107,1)]) ⟨prime_2,prime_3,prime_29,prime_3042107⟩ (by decide +kernel)
private theorem prime_536542549 : Nat.Prime 536542549 :=
  row_sound (p:=536542549) (a:=2) (fs:=[(2,2),(3,1),(2693,1),(16603,1)]) ⟨prime_2,prime_3,prime_2693,prime_16603⟩ (by decide +kernel)
private theorem prime_536870837 : Nat.Prime 536870837 :=
  row_sound (p:=536870837) (a:=2) (fs:=[(2,2),(151,1),(373,1),(2383,1)]) ⟨prime_2,prime_151,prime_373,prime_2383⟩ (by decide +kernel)
private theorem prime_536870839 : Nat.Prime 536870839 :=
  row_sound (p:=536870839) (a:=3) (fs:=[(2,1),(3,1),(7,1),(12782639,1)]) ⟨prime_2,prime_3,prime_7,prime_12782639⟩ (by decide +kernel)
private theorem prime_536870849 : Nat.Prime 536870849 :=
  row_sound (p:=536870849) (a:=3) (fs:=[(2,6),(47,1),(178481,1)]) ⟨prime_2,prime_47,prime_178481⟩ (by decide +kernel)
private theorem prime_536870869 : Nat.Prime 536870869 :=
  row_sound (p:=536870869) (a:=2) (fs:=[(2,2),(3,1),(4889,1),(9151,1)]) ⟨prime_2,prime_3,prime_4889,prime_9151⟩ (by decide +kernel)
private theorem prime_536870879 : Nat.Prime 536870879 :=
  row_sound (p:=536870879) (a:=19) (fs:=[(2,1),(19,1),(14128181,1)]) ⟨prime_2,prime_19,prime_14128181⟩ (by decide +kernel)
private theorem prime_536870909 : Nat.Prime 536870909 :=
  row_sound (p:=536870909) (a:=2) (fs:=[(2,2),(7,1),(73,1),(262657,1)]) ⟨prime_2,prime_7,prime_73,prime_262657⟩ (by decide +kernel)
private theorem prime_612782531 : Nat.Prime 612782531 :=
  row_sound (p:=612782531) (a:=2) (fs:=[(2,1),(5,1),(37,1),(1656169,1)]) ⟨prime_2,prime_5,prime_37,prime_1656169⟩ (by decide +kernel)
private theorem prime_641046337 : Nat.Prime 641046337 :=
  row_sound (p:=641046337) (a:=10) (fs:=[(2,6),(3,1),(7,1),(17,1),(28057,1)]) ⟨prime_2,prime_3,prime_7,prime_17,prime_28057⟩ (by decide +kernel)
private theorem prime_711297863 : Nat.Prime 711297863 :=
  row_sound (p:=711297863) (a:=5) (fs:=[(2,1),(11,1),(23,1),(67,1),(20981,1)]) ⟨prime_2,prime_11,prime_23,prime_67,prime_20981⟩ (by decide +kernel)
private theorem prime_769721423 : Nat.Prime 769721423 :=
  row_sound (p:=769721423) (a:=5) (fs:=[(2,1),(29,1),(113,1),(117443,1)]) ⟨prime_2,prime_29,prime_113,prime_117443⟩ (by decide +kernel)
private theorem prime_863626859 : Nat.Prime 863626859 :=
  row_sound (p:=863626859) (a:=2) (fs:=[(2,1),(431813429,1)]) ⟨prime_2,prime_431813429⟩ (by decide +kernel)
private theorem prime_865206863 : Nat.Prime 865206863 :=
  row_sound (p:=865206863) (a:=5) (fs:=[(2,1),(13,1),(33277187,1)]) ⟨prime_2,prime_13,prime_33277187⟩ (by decide +kernel)
private theorem prime_898083451 : Nat.Prime 898083451 :=
  row_sound (p:=898083451) (a:=2) (fs:=[(2,1),(3,4),(5,2),(11,1),(19,1),(1061,1)]) ⟨prime_2,prime_3,prime_5,prime_11,prime_19,prime_1061⟩ (by decide +kernel)
private theorem prime_1011393049 : Nat.Prime 1011393049 :=
  row_sound (p:=1011393049) (a:=23) (fs:=[(2,3),(3,1),(42141377,1)]) ⟨prime_2,prime_3,prime_42141377⟩ (by decide +kernel)
private theorem prime_1015597237 : Nat.Prime 1015597237 :=
  row_sound (p:=1015597237) (a:=2) (fs:=[(2,2),(3,1),(53,1),(1596851,1)]) ⟨prime_2,prime_3,prime_53,prime_1596851⟩ (by decide +kernel)
private theorem prime_1028512813 : Nat.Prime 1028512813 :=
  row_sound (p:=1028512813) (a:=5) (fs:=[(2,2),(3,1),(3457,1),(24793,1)]) ⟨prime_2,prime_3,prime_3457,prime_24793⟩ (by decide +kernel)
private theorem prime_1040503753 : Nat.Prime 1040503753 :=
  row_sound (p:=1040503753) (a:=5) (fs:=[(2,3),(3,3),(439,1),(10973,1)]) ⟨prime_2,prime_3,prime_439,prime_10973⟩ (by decide +kernel)
private theorem prime_1059661583 : Nat.Prime 1059661583 :=
  row_sound (p:=1059661583) (a:=5) (fs:=[(2,1),(7,1),(2683,1),(28211,1)]) ⟨prime_2,prime_7,prime_2683,prime_28211⟩ (by decide +kernel)
private theorem prime_1065608431 : Nat.Prime 1065608431 :=
  row_sound (p:=1065608431) (a:=3) (fs:=[(2,1),(3,1),(5,1),(35520281,1)]) ⟨prime_2,prime_3,prime_5,prime_35520281⟩ (by decide +kernel)
private theorem prime_1205736689 : Nat.Prime 1205736689 :=
  row_sound (p:=1205736689) (a:=6) (fs:=[(2,4),(13,1),(5796811,1)]) ⟨prime_2,prime_13,prime_5796811⟩ (by decide +kernel)
private theorem prime_1260413137 : Nat.Prime 1260413137 :=
  row_sound (p:=1260413137) (a:=10) (fs:=[(2,4),(3,4),(281,1),(3461,1)]) ⟨prime_2,prime_3,prime_281,prime_3461⟩ (by decide +kernel)
private theorem prime_1261134887 : Nat.Prime 1261134887 :=
  row_sound (p:=1261134887) (a:=5) (fs:=[(2,1),(11,1),(57324313,1)]) ⟨prime_2,prime_11,prime_57324313⟩ (by decide +kernel)
private theorem prime_1289492333 : Nat.Prime 1289492333 :=
  row_sound (p:=1289492333) (a:=2) (fs:=[(2,2),(23,1),(53,1),(373,1),(709,1)]) ⟨prime_2,prime_23,prime_53,prime_373,prime_709⟩ (by decide +kernel)
private theorem prime_1318888297 : Nat.Prime 1318888297 :=
  row_sound (p:=1318888297) (a:=5) (fs:=[(2,3),(3,2),(11,1),(1665263,1)]) ⟨prime_2,prime_3,prime_11,prime_1665263⟩ (by decide +kernel)
private theorem prime_1372265723 : Nat.Prime 1372265723 :=
  row_sound (p:=1372265723) (a:=2) (fs:=[(2,1),(157,1),(4370273,1)]) ⟨prime_2,prime_157,prime_4370273⟩ (by decide +kernel)
private theorem prime_1417652221 : Nat.Prime 1417652221 :=
  row_sound (p:=1417652221) (a:=2) (fs:=[(2,2),(3,1),(5,1),(23627537,1)]) ⟨prime_2,prime_3,prime_5,prime_23627537⟩ (by decide +kernel)
private theorem prime_1482000967 : Nat.Prime 1482000967 :=
  row_sound (p:=1482000967) (a:=3) (fs:=[(2,1),(3,2),(82333387,1)]) ⟨prime_2,prime_3,prime_82333387⟩ (by decide +kernel)
private theorem prime_1571305157 : Nat.Prime 1571305157 :=
  row_sound (p:=1571305157) (a:=2) (fs:=[(2,2),(41,1),(9581129,1)]) ⟨prime_2,prime_41,prime_9581129⟩ (by decide +kernel)
private theorem prime_1794585439 : Nat.Prime 1794585439 :=
  row_sound (p:=1794585439) (a:=3) (fs:=[(2,1),(3,2),(127,1),(785033,1)]) ⟨prime_2,prime_3,prime_127,prime_785033⟩ (by decide +kernel)
private theorem prime_2161340663 : Nat.Prime 2161340663 :=
  row_sound (p:=2161340663) (a:=5) (fs:=[(2,1),(13,2),(17,1),(376147,1)]) ⟨prime_2,prime_13,prime_17,prime_376147⟩ (by decide +kernel)
private theorem prime_2222657621 : Nat.Prime 2222657621 :=
  row_sound (p:=2222657621) (a:=2) (fs:=[(2,2),(5,1),(19,1),(5849099,1)]) ⟨prime_2,prime_5,prime_19,prime_5849099⟩ (by decide +kernel)
private theorem prime_2720862983 : Nat.Prime 2720862983 :=
  row_sound (p:=2720862983) (a:=5) (fs:=[(2,1),(107,1),(379,1),(33547,1)]) ⟨prime_2,prime_107,prime_379,prime_33547⟩ (by decide +kernel)
private theorem prime_2924011463 : Nat.Prime 2924011463 :=
  row_sound (p:=2924011463) (a:=5) (fs:=[(2,1),(149,1),(347,1),(28277,1)]) ⟨prime_2,prime_149,prime_347,prime_28277⟩ (by decide +kernel)
private theorem prime_2957148071 : Nat.Prime 2957148071 :=
  row_sound (p:=2957148071) (a:=11) (fs:=[(2,1),(5,1),(83,1),(353,1),(10093,1)]) ⟨prime_2,prime_5,prime_83,prime_353,prime_10093⟩ (by decide +kernel)
private theorem prime_3177950033 : Nat.Prime 3177950033 :=
  row_sound (p:=3177950033) (a:=3) (fs:=[(2,4),(19,1),(2087,1),(5009,1)]) ⟨prime_2,prime_19,prime_2087,prime_5009⟩ (by decide +kernel)
private theorem prime_3189738127 : Nat.Prime 3189738127 :=
  row_sound (p:=3189738127) (a:=5) (fs:=[(2,1),(3,1),(19,1),(131,1),(213589,1)]) ⟨prime_2,prime_3,prime_19,prime_131,prime_213589⟩ (by decide +kernel)
private theorem prime_3585179033 : Nat.Prime 3585179033 :=
  row_sound (p:=3585179033) (a:=3) (fs:=[(2,3),(9679,1),(46301,1)]) ⟨prime_2,prime_9679,prime_46301⟩ (by decide +kernel)
private theorem prime_3595145171 : Nat.Prime 3595145171 :=
  row_sound (p:=3595145171) (a:=2) (fs:=[(2,1),(5,1),(541,1),(664537,1)]) ⟨prime_2,prime_5,prime_541,prime_664537⟩ (by decide +kernel)
private theorem prime_3877085189 : Nat.Prime 3877085189 :=
  row_sound (p:=3877085189) (a:=2) (fs:=[(2,2),(73,1),(13277689,1)]) ⟨prime_2,prime_73,prime_13277689⟩ (by decide +kernel)
private theorem prime_4008004529 : Nat.Prime 4008004529 :=
  row_sound (p:=4008004529) (a:=3) (fs:=[(2,4),(11,1),(41,1),(71,1),(7823,1)]) ⟨prime_2,prime_11,prime_41,prime_71,prime_7823⟩ (by decide +kernel)
private theorem prime_4062388949 : Nat.Prime 4062388949 :=
  row_sound (p:=4062388949) (a:=2) (fs:=[(2,2),(1015597237,1)]) ⟨prime_2,prime_1015597237⟩ (by decide +kernel)
private theorem prime_4267787179 : Nat.Prime 4267787179 :=
  row_sound (p:=4267787179) (a:=3) (fs:=[(2,1),(3,1),(711297863,1)]) ⟨prime_2,prime_3,prime_711297863⟩ (by decide +kernel)
private theorem prime_5334703753 : Nat.Prime 5334703753 :=
  row_sound (p:=5334703753) (a:=15) (fs:=[(2,3),(3,1),(7,1),(31754189,1)]) ⟨prime_2,prime_3,prime_7,prime_31754189⟩ (by decide +kernel)
private theorem prime_5544905243 : Nat.Prime 5544905243 :=
  row_sound (p:=5544905243) (a:=2) (fs:=[(2,1),(19,1),(145918559,1)]) ⟨prime_2,prime_19,prime_145918559⟩ (by decide +kernel)
private theorem prime_7322326741 : Nat.Prime 7322326741 :=
  row_sound (p:=7322326741) (a:=17) (fs:=[(2,2),(3,2),(5,1),(40679593,1)]) ⟨prime_2,prime_3,prime_5,prime_40679593⟩ (by decide +kernel)
private theorem prime_7323034991 : Nat.Prime 7323034991 :=
  row_sound (p:=7323034991) (a:=17) (fs:=[(2,1),(5,1),(179,1),(4091081,1)]) ⟨prime_2,prime_5,prime_179,prime_4091081⟩ (by decide +kernel)
private theorem prime_8072642009 : Nat.Prime 8072642009 :=
  row_sound (p:=8072642009) (a:=3) (fs:=[(2,3),(16573,1),(60887,1)]) ⟨prime_2,prime_16573,prime_60887⟩ (by decide +kernel)
private theorem prime_8754014767 : Nat.Prime 8754014767 :=
  row_sound (p:=8754014767) (a:=3) (fs:=[(2,1),(3,1),(7,1),(137,1),(389,1),(3911,1)]) ⟨prime_2,prime_3,prime_7,prime_137,prime_389,prime_3911⟩ (by decide +kernel)
private theorem prime_8863167451 : Nat.Prime 8863167451 :=
  row_sound (p:=8863167451) (a:=2) (fs:=[(2,1),(3,1),(5,2),(83,1),(443,1),(1607,1)]) ⟨prime_2,prime_3,prime_5,prime_83,prime_443,prime_1607⟩ (by decide +kernel)
private theorem prime_9267282967 : Nat.Prime 9267282967 :=
  row_sound (p:=9267282967) (a:=3) (fs:=[(2,1),(3,1),(9391,1),(164471,1)]) ⟨prime_2,prime_3,prime_9391,prime_164471⟩ (by decide +kernel)
private theorem prime_9834620963 : Nat.Prime 9834620963 :=
  row_sound (p:=9834620963) (a:=2) (fs:=[(2,1),(601,1),(8181881,1)]) ⟨prime_2,prime_601,prime_8181881⟩ (by decide +kernel)
private theorem prime_10133000963 : Nat.Prime 10133000963 :=
  row_sound (p:=10133000963) (a:=2) (fs:=[(2,1),(7,2),(3119,1),(33151,1)]) ⟨prime_2,prime_7,prime_3119,prime_33151⟩ (by decide +kernel)
private theorem prime_13965896939 : Nat.Prime 13965896939 :=
  row_sound (p:=13965896939) (a:=6) (fs:=[(2,1),(7,1),(37,1),(26961191,1)]) ⟨prime_2,prime_7,prime_37,prime_26961191⟩ (by decide +kernel)
private theorem prime_15473907997 : Nat.Prime 15473907997 :=
  row_sound (p:=15473907997) (a:=2) (fs:=[(2,2),(3,1),(1289492333,1)]) ⟨prime_2,prime_3,prime_1289492333⟩ (by decide +kernel)
private theorem prime_16074477229 : Nat.Prime 16074477229 :=
  row_sound (p:=16074477229) (a:=2) (fs:=[(2,2),(3,1),(17,1),(257,2),(1193,1)]) ⟨prime_2,prime_3,prime_17,prime_257,prime_1193⟩ (by decide +kernel)
private theorem prime_18071701057 : Nat.Prime 18071701057 :=
  row_sound (p:=18071701057) (a:=13) (fs:=[(2,6),(3,2),(31374481,1)]) ⟨prime_2,prime_3,prime_31374481⟩ (by decide +kernel)
private theorem prime_23305273427 : Nat.Prime 23305273427 :=
  row_sound (p:=23305273427) (a:=2) (fs:=[(2,1),(719,1),(857,1),(18911,1)]) ⟨prime_2,prime_719,prime_857,prime_18911⟩ (by decide +kernel)
private theorem prime_23846189677 : Nat.Prime 23846189677 :=
  row_sound (p:=23846189677) (a:=2) (fs:=[(2,2),(3,1),(2417,1),(822169,1)]) ⟨prime_2,prime_3,prime_2417,prime_822169⟩ (by decide +kernel)
private theorem prime_24984035471 : Nat.Prime 24984035471 :=
  row_sound (p:=24984035471) (a:=17) (fs:=[(2,1),(5,1),(173,1),(14441639,1)]) ⟨prime_2,prime_5,prime_173,prime_14441639⟩ (by decide +kernel)
private theorem prime_27079871851 : Nat.Prime 27079871851 :=
  row_sound (p:=27079871851) (a:=10) (fs:=[(2,1),(3,2),(5,2),(1063,1),(56611,1)]) ⟨prime_2,prime_3,prime_5,prime_1063,prime_56611⟩ (by decide +kernel)
private theorem prime_27196776799 : Nat.Prime 27196776799 :=
  row_sound (p:=27196776799) (a:=3) (fs:=[(2,1),(3,1),(1129,1),(4014877,1)]) ⟨prime_2,prime_3,prime_1129,prime_4014877⟩ (by decide +kernel)
private theorem prime_32231796433 : Nat.Prime 32231796433 :=
  row_sound (p:=32231796433) (a:=10) (fs:=[(2,4),(3,1),(11,1),(6761,1),(9029,1)]) ⟨prime_2,prime_3,prime_11,prime_6761,prime_9029⟩ (by decide +kernel)
private theorem prime_33294771947 : Nat.Prime 33294771947 :=
  row_sound (p:=33294771947) (a:=2) (fs:=[(2,1),(43,1),(387148511,1)]) ⟨prime_2,prime_43,prime_387148511⟩ (by decide +kernel)
private theorem prime_38413040909 : Nat.Prime 38413040909 :=
  row_sound (p:=38413040909) (a:=2) (fs:=[(2,2),(11,2),(1279,1),(62053,1)]) ⟨prime_2,prime_11,prime_1279,prime_62053⟩ (by decide +kernel)
private theorem prime_43938209947 : Nat.Prime 43938209947 :=
  row_sound (p:=43938209947) (a:=2) (fs:=[(2,1),(3,1),(7323034991,1)]) ⟨prime_2,prime_3,prime_7323034991⟩ (by decide +kernel)
private theorem prime_67442462159 : Nat.Prime 67442462159 :=
  row_sound (p:=67442462159) (a:=7) (fs:=[(2,1),(53,1),(103,1),(6177181,1)]) ⟨prime_2,prime_53,prime_103,prime_6177181⟩ (by decide +kernel)
private theorem prime_72920724727 : Nat.Prime 72920724727 :=
  row_sound (p:=72920724727) (a:=3) (fs:=[(2,1),(3,1),(37,1),(328471733,1)]) ⟨prime_2,prime_3,prime_37,prime_328471733⟩ (by decide +kernel)
private theorem prime_88631674511 : Nat.Prime 88631674511 :=
  row_sound (p:=88631674511) (a:=7) (fs:=[(2,1),(5,1),(8863167451,1)]) ⟨prime_2,prime_5,prime_8863167451⟩ (by decide +kernel)
private theorem prime_88773228671 : Nat.Prime 88773228671 :=
  row_sound (p:=88773228671) (a:=14) (fs:=[(2,1),(5,1),(7,1),(43,1),(29492767,1)]) ⟨prime_2,prime_5,prime_7,prime_43,prime_29492767⟩ (by decide +kernel)
private theorem prime_89808345101 : Nat.Prime 89808345101 :=
  row_sound (p:=89808345101) (a:=2) (fs:=[(2,2),(5,2),(898083451,1)]) ⟨prime_2,prime_5,prime_898083451⟩ (by decide +kernel)
private theorem prime_96214696759 : Nat.Prime 96214696759 :=
  row_sound (p:=96214696759) (a:=3) (fs:=[(2,1),(3,2),(1051,1),(5085881,1)]) ⟨prime_2,prime_3,prime_1051,prime_5085881⟩ (by decide +kernel)
private theorem prime_104211349211 : Nat.Prime 104211349211 :=
  row_sound (p:=104211349211) (a:=2) (fs:=[(2,1),(5,1),(367,1),(28395463,1)]) ⟨prime_2,prime_5,prime_367,prime_28395463⟩ (by decide +kernel)
private theorem prime_106456799089 : Nat.Prime 106456799089 :=
  row_sound (p:=106456799089) (a:=17) (fs:=[(2,4),(3,2),(157,1),(4708811,1)]) ⟨prime_2,prime_3,prime_157,prime_4708811⟩ (by decide +kernel)
private theorem prime_128741278051 : Nat.Prime 128741278051 :=
  row_sound (p:=128741278051) (a:=11) (fs:=[(2,1),(3,2),(5,2),(7,1),(11,1),(3715477,1)]) ⟨prime_2,prime_3,prime_5,prime_7,prime_11,prime_3715477⟩ (by decide +kernel)
private theorem prime_130992837467 : Nat.Prime 130992837467 :=
  row_sound (p:=130992837467) (a:=2) (fs:=[(2,1),(227,1),(288530479,1)]) ⟨prime_2,prime_227,prime_288530479⟩ (by decide +kernel)
private theorem prime_150926185259 : Nat.Prime 150926185259 :=
  row_sound (p:=150926185259) (a:=2) (fs:=[(2,1),(13723,1),(5499023,1)]) ⟨prime_2,prime_13723,prime_5499023⟩ (by decide +kernel)
private theorem prime_157405045981 : Nat.Prime 157405045981 :=
  row_sound (p:=157405045981) (a:=2) (fs:=[(2,2),(3,1),(5,1),(7,1),(13,1),(2749,1),(10487,1)]) ⟨prime_2,prime_3,prime_5,prime_7,prime_13,prime_2749,prime_10487⟩ (by decide +kernel)
private theorem prime_161523283021 : Nat.Prime 161523283021 :=
  row_sound (p:=161523283021) (a:=10) (fs:=[(2,2),(3,1),(5,1),(11,1),(29,1),(8439043,1)]) ⟨prime_2,prime_3,prime_5,prime_11,prime_29,prime_8439043⟩ (by decide +kernel)
private theorem prime_186788753299 : Nat.Prime 186788753299 :=
  row_sound (p:=186788753299) (a:=2) (fs:=[(2,1),(3,3),(7,1),(494150141,1)]) ⟨prime_2,prime_3,prime_7,prime_494150141⟩ (by decide +kernel)
private theorem prime_188095435849 : Nat.Prime 188095435849 :=
  row_sound (p:=188095435849) (a:=7) (fs:=[(2,3),(3,3),(29,1),(101,1),(127,1),(2341,1)]) ⟨prime_2,prime_3,prime_29,prime_101,prime_127,prime_2341⟩ (by decide +kernel)
private theorem prime_193825134331 : Nat.Prime 193825134331 :=
  row_sound (p:=193825134331) (a:=12) (fs:=[(2,1),(3,1),(5,1),(17,1),(380049283,1)]) ⟨prime_2,prime_3,prime_5,prime_17,prime_380049283⟩ (by decide +kernel)
private theorem prime_199616588749 : Nat.Prime 199616588749 :=
  row_sound (p:=199616588749) (a:=11) (fs:=[(2,2),(3,2),(5544905243,1)]) ⟨prime_2,prime_3,prime_5544905243⟩ (by decide +kernel)
private theorem prime_207633316087 : Nat.Prime 207633316087 :=
  row_sound (p:=207633316087) (a:=3) (fs:=[(2,1),(3,3),(7,2),(23,1),(31,1),(157,1),(701,1)]) ⟨prime_2,prime_3,prime_7,prime_23,prime_31,prime_157,prime_701⟩ (by decide +kernel)
private theorem prime_208422698423 : Nat.Prime 208422698423 :=
  row_sound (p:=208422698423) (a:=5) (fs:=[(2,1),(104211349211,1)]) ⟨prime_2,prime_104211349211⟩ (by decide +kernel)
private theorem prime_209687227033 : Nat.Prime 209687227033 :=
  row_sound (p:=209687227033) (a:=10) (fs:=[(2,3),(3,1),(3541,1),(2467373,1)]) ⟨prime_2,prime_3,prime_3541,prime_2467373⟩ (by decide +kernel)
private theorem prime_220059595163 : Nat.Prime 220059595163 :=
  row_sound (p:=220059595163) (a:=2) (fs:=[(2,1),(11,1),(37,1),(47,1),(5751989,1)]) ⟨prime_2,prime_11,prime_37,prime_47,prime_5751989⟩ (by decide +kernel)
private theorem prime_244660168079 : Nat.Prime 244660168079 :=
  row_sound (p:=244660168079) (a:=13) (fs:=[(2,1),(97,1),(1261134887,1)]) ⟨prime_2,prime_97,prime_1261134887⟩ (by decide +kernel)
private theorem prime_273115580743 : Nat.Prime 273115580743 :=
  row_sound (p:=273115580743) (a:=5) (fs:=[(2,1),(3,2),(6607,1),(2296517,1)]) ⟨prime_2,prime_3,prime_6607,prime_2296517⟩ (by decide +kernel)
private theorem prime_288489179579 : Nat.Prime 288489179579 :=
  row_sound (p:=288489179579) (a:=6) (fs:=[(2,1),(271,1),(9901,1),(53759,1)]) ⟨prime_2,prime_271,prime_9901,prime_53759⟩ (by decide +kernel)
private theorem prime_366728175587 : Nat.Prime 366728175587 :=
  row_sound (p:=366728175587) (a:=2) (fs:=[(2,1),(249383,1),(735271,1)]) ⟨prime_2,prime_249383,prime_735271⟩ (by decide +kernel)
private theorem prime_389908849793 : Nat.Prime 389908849793 :=
  row_sound (p:=389908849793) (a:=3) (fs:=[(2,7),(7,1),(11,1),(31,1),(1276147,1)]) ⟨prime_2,prime_7,prime_11,prime_31,prime_1276147⟩ (by decide +kernel)
private theorem prime_398539291991 : Nat.Prime 398539291991 :=
  row_sound (p:=398539291991) (a:=7) (fs:=[(2,1),(5,1),(7,1),(19,1),(199,1),(1505797,1)]) ⟨prime_2,prime_5,prime_7,prime_19,prime_199,prime_1505797⟩ (by decide +kernel)
private theorem prime_417688836049 : Nat.Prime 417688836049 :=
  row_sound (p:=417688836049) (a:=17) (fs:=[(2,4),(3,2),(11,1),(23,1),(29,1),(61,1),(6481,1)]) ⟨prime_2,prime_3,prime_11,prime_23,prime_29,prime_61,prime_6481⟩ (by decide +kernel)
private theorem prime_438983533589 : Nat.Prime 438983533589 :=
  row_sound (p:=438983533589) (a:=2) (fs:=[(2,2),(31,1),(83,1),(149,1),(293,1),(977,1)]) ⟨prime_2,prime_31,prime_83,prime_149,prime_293,prime_977⟩ (by decide +kernel)
private theorem prime_507287724451 : Nat.Prime 507287724451 :=
  row_sound (p:=507287724451) (a:=2) (fs:=[(2,1),(3,1),(5,2),(13,1),(11681,1),(22271,1)]) ⟨prime_2,prime_3,prime_5,prime_13,prime_11681,prime_22271⟩ (by decide +kernel)
private theorem prime_539539697273 : Nat.Prime 539539697273 :=
  row_sound (p:=539539697273) (a:=3) (fs:=[(2,3),(67442462159,1)]) ⟨prime_2,prime_67442462159⟩ (by decide +kernel)
private theorem prime_548975929321 : Nat.Prime 548975929321 :=
  row_sound (p:=548975929321) (a:=22) (fs:=[(2,3),(3,2),(5,1),(7,1),(13,2),(1289039,1)]) ⟨prime_2,prime_3,prime_5,prime_7,prime_13,prime_1289039⟩ (by decide +kernel)
private theorem prime_564466365707 : Nat.Prime 564466365707 :=
  row_sound (p:=564466365707) (a:=2) (fs:=[(2,1),(167,1),(211,1),(8009569,1)]) ⟨prime_2,prime_167,prime_211,prime_8009569⟩ (by decide +kernel)
private theorem prime_753025481063 : Nat.Prime 753025481063 :=
  row_sound (p:=753025481063) (a:=5) (fs:=[(2,1),(47,1),(229,1),(34982137,1)]) ⟨prime_2,prime_47,prime_229,prime_34982137⟩ (by decide +kernel)
private theorem prime_903018106279 : Nat.Prime 903018106279 :=
  row_sound (p:=903018106279) (a:=3) (fs:=[(2,1),(3,2),(17,1),(107,1),(659,1),(41851,1)]) ⟨prime_2,prime_3,prime_17,prime_107,prime_659,prime_41851⟩ (by decide +kernel)
private theorem prime_922850491687 : Nat.Prime 922850491687 :=
  row_sound (p:=922850491687) (a:=3) (fs:=[(2,1),(3,1),(251,1),(612782531,1)]) ⟨prime_2,prime_3,prime_251,prime_612782531⟩ (by decide +kernel)
private theorem prime_936905807927 : Nat.Prime 936905807927 :=
  row_sound (p:=936905807927) (a:=5) (fs:=[(2,1),(11,2),(457,1),(1873,1),(4523,1)]) ⟨prime_2,prime_11,prime_457,prime_1873,prime_4523⟩ (by decide +kernel)
private theorem prime_1025247889537 : Nat.Prime 1025247889537 :=
  row_sound (p:=1025247889537) (a:=15) (fs:=[(2,7),(3,1),(13,1),(205378183,1)]) ⟨prime_2,prime_3,prime_13,prime_205378183⟩ (by decide +kernel)
private theorem prime_1086103800589 : Nat.Prime 1086103800589 :=
  row_sound (p:=1086103800589) (a:=2) (fs:=[(2,2),(3,1),(71,1),(16217,1),(78607,1)]) ⟨prime_2,prime_3,prime_71,prime_16217,prime_78607⟩ (by decide +kernel)
private theorem prime_1506050962127 : Nat.Prime 1506050962127 :=
  row_sound (p:=1506050962127) (a:=5) (fs:=[(2,1),(753025481063,1)]) ⟨prime_2,prime_753025481063⟩ (by decide +kernel)
private theorem prime_1507380001157 : Nat.Prime 1507380001157 :=
  row_sound (p:=1507380001157) (a:=2) (fs:=[(2,2),(2437,1),(154634797,1)]) ⟨prime_2,prime_2437,prime_154634797⟩ (by decide +kernel)
private theorem prime_1670755344197 : Nat.Prime 1670755344197 :=
  row_sound (p:=1670755344197) (a:=2) (fs:=[(2,2),(417688836049,1)]) ⟨prime_2,prime_417688836049⟩ (by decide +kernel)
private theorem prime_2202646146287 : Nat.Prime 2202646146287 :=
  row_sound (p:=2202646146287) (a:=5) (fs:=[(2,1),(101,1),(2179,1),(5004217,1)]) ⟨prime_2,prime_101,prime_2179,prime_5004217⟩ (by decide +kernel)
private theorem prime_2248708131661 : Nat.Prime 2248708131661 :=
  row_sound (p:=2248708131661) (a:=7) (fs:=[(2,2),(3,1),(5,1),(16477,1),(2274593,1)]) ⟨prime_2,prime_3,prime_5,prime_16477,prime_2274593⟩ (by decide +kernel)
private theorem prime_2407530083279 : Nat.Prime 2407530083279 :=
  row_sound (p:=2407530083279) (a:=19) (fs:=[(2,1),(149,1),(199,1),(40597789,1)]) ⟨prime_2,prime_149,prime_199,prime_40597789⟩ (by decide +kernel)
private theorem prime_2461134603691 : Nat.Prime 2461134603691 :=
  row_sound (p:=2461134603691) (a:=2) (fs:=[(2,1),(3,3),(5,1),(7,2),(186026803,1)]) ⟨prime_2,prime_3,prime_5,prime_7,prime_186026803⟩ (by decide +kernel)
private theorem prime_2545259364943 : Nat.Prime 2545259364943 :=
  row_sound (p:=2545259364943) (a:=3) (fs:=[(2,1),(3,1),(7,1),(33287,1),(1820573,1)]) ⟨prime_2,prime_3,prime_7,prime_33287,prime_1820573⟩ (by decide +kernel)
private theorem prime_3367938853171 : Nat.Prime 3367938853171 :=
  row_sound (p:=3367938853171) (a:=2) (fs:=[(2,1),(3,2),(5,1),(37,1),(1011393049,1)]) ⟨prime_2,prime_3,prime_5,prime_37,prime_1011393049⟩ (by decide +kernel)
private theorem prime_3368270300861 : Nat.Prime 3368270300861 :=
  row_sound (p:=3368270300861) (a:=2) (fs:=[(2,2),(5,1),(23,1),(7322326741,1)]) ⟨prime_2,prime_5,prime_23,prime_7322326741⟩ (by decide +kernel)
private theorem prime_5668890067517 : Nat.Prime 5668890067517 :=
  row_sound (p:=5668890067517) (a:=2) (fs:=[(2,2),(13,1),(37,1),(2903,1),(1014953,1)]) ⟨prime_2,prime_13,prime_37,prime_2903,prime_1014953⟩ (by decide +kernel)
private theorem prime_6703376976553 : Nat.Prime 6703376976553 :=
  row_sound (p:=6703376976553) (a:=7) (fs:=[(2,3),(3,1),(20731,1),(13472933,1)]) ⟨prime_2,prime_3,prime_20731,prime_13472933⟩ (by decide +kernel)
private theorem prime_7047956753329 : Nat.Prime 7047956753329 :=
  row_sound (p:=7047956753329) (a:=13) (fs:=[(2,4),(3,1),(107,1),(1372265723,1)]) ⟨prime_2,prime_3,prime_107,prime_1372265723⟩ (by decide +kernel)
private theorem prime_7122903481121 : Nat.Prime 7122903481121 :=
  row_sound (p:=7122903481121) (a:=6) (fs:=[(2,5),(5,1),(7,1),(2267,1),(2805353,1)]) ⟨prime_2,prime_5,prime_7,prime_2267,prime_2805353⟩ (by decide +kernel)
private theorem prime_9158739953843 : Nat.Prime 9158739953843 :=
  row_sound (p:=9158739953843) (a:=2) (fs:=[(2,1),(29,1),(37,1),(3209,1),(1329953,1)]) ⟨prime_2,prime_29,prime_37,prime_3209,prime_1329953⟩ (by decide +kernel)
private theorem prime_9440879274347 : Nat.Prime 9440879274347 :=
  row_sound (p:=9440879274347) (a:=2) (fs:=[(2,1),(13,1),(6857,1),(52954753,1)]) ⟨prime_2,prime_13,prime_6857,prime_52954753⟩ (by decide +kernel)
private theorem prime_14245806962243 : Nat.Prime 14245806962243 :=
  row_sound (p:=14245806962243) (a:=2) (fs:=[(2,1),(7122903481121,1)]) ⟨prime_2,prime_7122903481121⟩ (by decide +kernel)
private theorem prime_16329149366683 : Nat.Prime 16329149366683 :=
  row_sound (p:=16329149366683) (a:=3) (fs:=[(2,1),(3,1),(757,1),(3595145171,1)]) ⟨prime_2,prime_3,prime_757,prime_3595145171⟩ (by decide +kernel)
private theorem prime_16931545532141 : Nat.Prime 16931545532141 :=
  row_sound (p:=16931545532141) (a:=3) (fs:=[(2,2),(5,1),(29,1),(47,1),(3943,1),(157523,1)]) ⟨prime_2,prime_5,prime_29,prime_47,prime_3943,prime_157523⟩ (by decide +kernel)
private theorem prime_17110645919401 : Nat.Prime 17110645919401 :=
  row_sound (p:=17110645919401) (a:=13) (fs:=[(2,3),(3,1),(5,2),(11,1),(2143,1),(1209763,1)]) ⟨prime_2,prime_3,prime_5,prime_11,prime_2143,prime_1209763⟩ (by decide +kernel)
private theorem prime_25073714199881 : Nat.Prime 25073714199881 :=
  row_sound (p:=25073714199881) (a:=3) (fs:=[(2,3),(5,1),(61,1),(3851,1),(2668427,1)]) ⟨prime_2,prime_5,prime_61,prime_3851,prime_2668427⟩ (by decide +kernel)
private theorem prime_26009045719009 : Nat.Prime 26009045719009 :=
  row_sound (p:=26009045719009) (a:=13) (fs:=[(2,5),(3,1),(11,1),(17,1),(67,1),(3527,1),(6131,1)]) ⟨prime_2,prime_3,prime_11,prime_17,prime_67,prime_3527,prime_6131⟩ (by decide +kernel)
private theorem prime_28556438567807 : Nat.Prime 28556438567807 :=
  row_sound (p:=28556438567807) (a:=5) (fs:=[(2,1),(109,1),(130992837467,1)]) ⟨prime_2,prime_109,prime_130992837467⟩ (by decide +kernel)
private theorem prime_30837046048019 : Nat.Prime 30837046048019 :=
  row_sound (p:=30837046048019) (a:=2) (fs:=[(2,1),(7,1),(2202646146287,1)]) ⟨prime_2,prime_7,prime_2202646146287⟩ (by decide +kernel)
private theorem prime_54778524840929 : Nat.Prime 54778524840929 :=
  row_sound (p:=54778524840929) (a:=3) (fs:=[(2,5),(7,1),(4547,1),(53782051,1)]) ⟨prime_2,prime_7,prime_4547,prime_53782051⟩ (by decide +kernel)
private theorem prime_75049458282059 : Nat.Prime 75049458282059 :=
  row_sound (p:=75049458282059) (a:=2) (fs:=[(2,1),(13,1),(263,1),(88811,1),(123581,1)]) ⟨prime_2,prime_13,prime_263,prime_88811,prime_123581⟩ (by decide +kernel)
private theorem prime_83311254262969 : Nat.Prime 83311254262969 :=
  row_sound (p:=83311254262969) (a:=7) (fs:=[(2,3),(3,1),(23,1),(150926185259,1)]) ⟨prime_2,prime_3,prime_23,prime_150926185259⟩ (by decide +kernel)
private theorem prime_99551368121531 : Nat.Prime 99551368121531 :=
  row_sound (p:=99551368121531) (a:=2) (fs:=[(2,1),(5,1),(13,1),(23,1),(33294771947,1)]) ⟨prime_2,prime_5,prime_13,prime_23,prime_33294771947⟩ (by decide +kernel)
private theorem prime_105825330557923 : Nat.Prime 105825330557923 :=
  row_sound (p:=105825330557923) (a:=2) (fs:=[(2,1),(3,1),(137,1),(128741278051,1)]) ⟨prime_2,prime_3,prime_137,prime_128741278051⟩ (by decide +kernel)
private theorem prime_109765194230491 : Nat.Prime 109765194230491 :=
  row_sound (p:=109765194230491) (a:=2) (fs:=[(2,1),(3,1),(5,1),(445699,1),(8209217,1)]) ⟨prime_2,prime_3,prime_5,prime_445699,prime_8209217⟩ (by decide +kernel)
private theorem prime_127180743218381 : Nat.Prime 127180743218381 :=
  row_sound (p:=127180743218381) (a:=7) (fs:=[(2,2),(5,1),(2125157,1),(2992267,1)]) ⟨prime_2,prime_5,prime_2125157,prime_2992267⟩ (by decide +kernel)
private theorem prime_129483717654331 : Nat.Prime 129483717654331 :=
  row_sound (p:=129483717654331) (a:=2) (fs:=[(2,1),(3,2),(5,1),(13,1),(26557,1),(4167257,1)]) ⟨prime_2,prime_3,prime_5,prime_13,prime_26557,prime_4167257⟩ (by decide +kernel)
private theorem prime_136649381163203 : Nat.Prime 136649381163203 :=
  row_sound (p:=136649381163203) (a:=2) (fs:=[(2,1),(46103,1),(1482000967,1)]) ⟨prime_2,prime_46103,prime_1482000967⟩ (by decide +kernel)
private theorem prime_140782719634553 : Nat.Prime 140782719634553 :=
  row_sound (p:=140782719634553) (a:=3) (fs:=[(2,3),(61,1),(288489179579,1)]) ⟨prime_2,prime_61,prime_288489179579⟩ (by decide +kernel)
private theorem prime_146779946469251 : Nat.Prime 146779946469251 :=
  row_sound (p:=146779946469251) (a:=6) (fs:=[(2,1),(5,3),(37,1),(53,1),(8089,1),(37013,1)]) ⟨prime_2,prime_5,prime_37,prime_53,prime_8089,prime_37013⟩ (by decide +kernel)
private theorem prime_164394785993873 : Nat.Prime 164394785993873 :=
  row_sound (p:=164394785993873) (a:=5) (fs:=[(2,4),(7,2),(209687227033,1)]) ⟨prime_2,prime_7,prime_209687227033⟩ (by decide +kernel)
private theorem prime_176708025666869 : Nat.Prime 176708025666869 :=
  row_sound (p:=176708025666869) (a:=2) (fs:=[(2,2),(4149287,1),(10646891,1)]) ⟨prime_2,prime_4149287,prime_10646891⟩ (by decide +kernel)
private theorem prime_245757933320027 : Nat.Prime 245757933320027 :=
  row_sound (p:=245757933320027) (a:=2) (fs:=[(2,1),(29,1),(60343,1),(70218679,1)]) ⟨prime_2,prime_29,prime_60343,prime_70218679⟩ (by decide +kernel)
private theorem prime_260517910615951 : Nat.Prime 260517910615951 :=
  row_sound (p:=260517910615951) (a:=3) (fs:=[(2,1),(3,1),(5,2),(13,1),(59,1),(1453,1),(1558423,1)]) ⟨prime_2,prime_3,prime_5,prime_13,prime_59,prime_1453,prime_1558423⟩ (by decide +kernel)
private theorem prime_284916139244861 : Nat.Prime 284916139244861 :=
  row_sound (p:=284916139244861) (a:=2) (fs:=[(2,2),(5,1),(14245806962243,1)]) ⟨prime_2,prime_5,prime_14245806962243⟩ (by decide +kernel)
private theorem prime_355613810395411 : Nat.Prime 355613810395411 :=
  row_sound (p:=355613810395411) (a:=2) (fs:=[(2,1),(3,2),(5,1),(7,1),(564466365707,1)]) ⟨prime_2,prime_3,prime_5,prime_7,prime_564466365707⟩ (by decide +kernel)
private theorem prime_370044552576229 : Nat.Prime 370044552576229 :=
  row_sound (p:=370044552576229) (a:=2) (fs:=[(2,2),(3,1),(30837046048019,1)]) ⟨prime_2,prime_3,prime_30837046048019⟩ (by decide +kernel)
private theorem prime_414891651824999 : Nat.Prime 414891651824999 :=
  row_sound (p:=414891651824999) (a:=13) (fs:=[(2,1),(191,1),(1086103800589,1)]) ⟨prime_2,prime_191,prime_1086103800589⟩ (by decide +kernel)
private theorem prime_451153349937677 : Nat.Prime 451153349937677 :=
  row_sound (p:=451153349937677) (a:=2) (fs:=[(2,2),(461,1),(244660168079,1)]) ⟨prime_2,prime_461,prime_244660168079⟩ (by decide +kernel)
private theorem prime_489874481000491 : Nat.Prime 489874481000491 :=
  row_sound (p:=489874481000491) (a:=3) (fs:=[(2,1),(3,1),(5,1),(16329149366683,1)]) ⟨prime_2,prime_3,prime_5,prime_16329149366683⟩ (by decide +kernel)
private theorem prime_500548046219581 : Nat.Prime 500548046219581 :=
  row_sound (p:=500548046219581) (a:=2) (fs:=[(2,2),(3,1),(5,1),(53,1),(157405045981,1)]) ⟨prime_2,prime_3,prime_5,prime_53,prime_157405045981⟩ (by decide +kernel)
private theorem prime_573994928387431 : Nat.Prime 573994928387431 :=
  row_sound (p:=573994928387431) (a:=6) (fs:=[(2,1),(3,2),(5,1),(11,1),(3559,1),(162908923,1)]) ⟨prime_2,prime_3,prime_5,prime_11,prime_3559,prime_162908923⟩ (by decide +kernel)
private theorem prime_598653006327031 : Nat.Prime 598653006327031 :=
  row_sound (p:=598653006327031) (a:=3) (fs:=[(2,1),(3,1),(5,1),(137,1),(4099,1),(35534927,1)]) ⟨prime_2,prime_3,prime_5,prime_137,prime_4099,prime_35534927⟩ (by decide +kernel)
private theorem prime_626635139662607 : Nat.Prime 626635139662607 :=
  row_sound (p:=626635139662607) (a:=5) (fs:=[(2,1),(33809,1),(9267282967,1)]) ⟨prime_2,prime_33809,prime_9267282967⟩ (by decide +kernel)
private theorem prime_726714692419739 : Nat.Prime 726714692419739 :=
  row_sound (p:=726714692419739) (a:=6) (fs:=[(2,1),(11,1),(17,1),(19,1),(4943,1),(20689411,1)]) ⟨prime_2,prime_11,prime_17,prime_19,prime_4943,prime_20689411⟩ (by decide +kernel)
private theorem prime_927154058756383 : Nat.Prime 927154058756383 :=
  row_sound (p:=927154058756383) (a:=3) (fs:=[(2,1),(3,2),(67,1),(1327,1),(2953,1),(196187,1)]) ⟨prime_2,prime_3,prime_67,prime_1327,prime_2953,prime_196187⟩ (by decide +kernel)
private theorem prime_1126617623605709 : Nat.Prime 1126617623605709 :=
  row_sound (p:=1126617623605709) (a:=2) (fs:=[(2,2),(13,1),(251,1),(15497,1),(5569957,1)]) ⟨prime_2,prime_13,prime_251,prime_15497,prime_5569957⟩ (by decide +kernel)
private theorem prime_1154348658319183 : Nat.Prime 1154348658319183 :=
  row_sound (p:=1154348658319183) (a:=3) (fs:=[(2,1),(3,1),(23,1),(176531,1),(47384569,1)]) ⟨prime_2,prime_3,prime_23,prime_176531,prime_47384569⟩ (by decide +kernel)
private theorem prime_1216909054541137 : Nat.Prime 1216909054541137 :=
  row_sound (p:=1216909054541137) (a:=7) (fs:=[(2,4),(3,1),(11,1),(370387,1),(6222551,1)]) ⟨prime_2,prime_3,prime_11,prime_370387,prime_6222551⟩ (by decide +kernel)
private theorem prime_1687987012898639 : Nat.Prime 1687987012898639 :=
  row_sound (p:=1687987012898639) (a:=13) (fs:=[(2,1),(12779621,1),(66042139,1)]) ⟨prime_2,prime_12779621,prime_66042139⟩ (by decide +kernel)
private theorem prime_1991027362430621 : Nat.Prime 1991027362430621 :=
  row_sound (p:=1991027362430621) (a:=2) (fs:=[(2,2),(5,1),(99551368121531,1)]) ⟨prime_2,prime_5,prime_99551368121531⟩ (by decide +kernel)
private theorem prime_2977742742784891 : Nat.Prime 2977742742784891 :=
  row_sound (p:=2977742742784891) (a:=3) (fs:=[(2,1),(3,1),(5,1),(31,1),(3547,1),(5693,1),(158563,1)]) ⟨prime_2,prime_3,prime_5,prime_31,prime_3547,prime_5693,prime_158563⟩ (by decide +kernel)
private theorem prime_3597522064056859 : Nat.Prime 3597522064056859 :=
  row_sound (p:=3597522064056859) (a:=10) (fs:=[(2,1),(3,1),(7,1),(26953,1),(3177950033,1)]) ⟨prime_2,prime_3,prime_7,prime_26953,prime_3177950033⟩ (by decide +kernel)
private theorem prime_3779199277566043 : Nat.Prime 3779199277566043 :=
  row_sound (p:=3779199277566043) (a:=2) (fs:=[(2,1),(3,1),(11,1),(17,1),(3368270300861,1)]) ⟨prime_2,prime_3,prime_11,prime_17,prime_3368270300861⟩ (by decide +kernel)
private theorem prime_4593026846862011 : Nat.Prime 4593026846862011 :=
  row_sound (p:=4593026846862011) (a:=2) (fs:=[(2,1),(5,1),(29,1),(7019,1),(21221,1),(106331,1)]) ⟨prime_2,prime_5,prime_29,prime_7019,prime_21221,prime_106331⟩ (by decide +kernel)
private theorem prime_6127722982588399 : Nat.Prime 6127722982588399 :=
  row_sound (p:=6127722982588399) (a:=6) (fs:=[(2,1),(3,1),(320179,1),(3189738127,1)]) ⟨prime_2,prime_3,prime_320179,prime_3189738127⟩ (by decide +kernel)
private theorem prime_7357636398262187 : Nat.Prime 7357636398262187 :=
  row_sound (p:=7357636398262187) (a:=2) (fs:=[(2,1),(7331,1),(15679,1),(32005657,1)]) ⟨prime_2,prime_7331,prime_15679,prime_32005657⟩ (by decide +kernel)
private theorem prime_7852393252437091 : Nat.Prime 7852393252437091 :=
  row_sound (p:=7852393252437091) (a:=2) (fs:=[(2,1),(3,1),(5,1),(7,1),(53,1),(449,1),(1571305157,1)]) ⟨prime_2,prime_3,prime_5,prime_7,prime_53,prime_449,prime_1571305157⟩ (by decide +kernel)
private theorem prime_10174005693876347 : Nat.Prime 10174005693876347 :=
  row_sound (p:=10174005693876347) (a:=5) (fs:=[(2,1),(7,1),(726714692419739,1)]) ⟨prime_2,prime_7,prime_726714692419739⟩ (by decide +kernel)
private theorem prime_12145004739500981 : Nat.Prime 12145004739500981 :=
  row_sound (p:=12145004739500981) (a:=2) (fs:=[(2,2),(5,1),(3251,1),(186788753299,1)]) ⟨prime_2,prime_5,prime_3251,prime_186788753299⟩ (by decide +kernel)
private theorem prime_17254057358783633 : Nat.Prime 17254057358783633 :=
  row_sound (p:=17254057358783633) (a:=3) (fs:=[(2,4),(1151,1),(936905807927,1)]) ⟨prime_2,prime_1151,prime_936905807927⟩ (by decide +kernel)
private theorem prime_18912463487078869 : Nat.Prime 18912463487078869 :=
  row_sound (p:=18912463487078869) (a:=2) (fs:=[(2,2),(3,2),(7,1),(75049458282059,1)]) ⟨prime_2,prime_3,prime_7,prime_75049458282059⟩ (by decide +kernel)
private theorem prime_23838899212056139 : Nat.Prime 23838899212056139 :=
  row_sound (p:=23838899212056139) (a:=2) (fs:=[(2,1),(3,1),(7,1),(223,1),(2545259364943,1)]) ⟨prime_2,prime_3,prime_7,prime_223,prime_2545259364943⟩ (by decide +kernel)
private theorem prime_26905618193609957 : Nat.Prime 26905618193609957 :=
  row_sound (p:=26905618193609957) (a:=2) (fs:=[(2,2),(13711,1),(113909,1),(4306811,1)]) ⟨prime_2,prime_13711,prime_113909,prime_4306811⟩ (by decide +kernel)
private theorem prime_32905725534238567 : Nat.Prime 32905725534238567 :=
  row_sound (p:=32905725534238567) (a:=3) (fs:=[(2,1),(3,1),(19,1),(569,1),(507287724451,1)]) ⟨prime_2,prime_3,prime_19,prime_569,prime_507287724451⟩ (by decide +kernel)
private theorem prime_48357156578906009 : Nat.Prime 48357156578906009 :=
  row_sound (p:=48357156578906009) (a:=3) (fs:=[(2,3),(463,1),(154877,1),(84295201,1)]) ⟨prime_2,prime_463,prime_154877,prime_84295201⟩ (by decide +kernel)
private theorem prime_65501088588404977 : Nat.Prime 65501088588404977 :=
  row_sound (p:=65501088588404977) (a:=5) (fs:=[(2,4),(3,1),(13,1),(1483,1),(53773,1),(1316311,1)]) ⟨prime_2,prime_3,prime_13,prime_1483,prime_53773,prime_1316311⟩ (by decide +kernel)
private theorem prime_68108435486178107 : Nat.Prime 68108435486178107 :=
  row_sound (p:=68108435486178107) (a:=2) (fs:=[(2,1),(263,1),(129483717654331,1)]) ⟨prime_2,prime_263,prime_129483717654331⟩ (by decide +kernel)
private theorem prime_87167130885810049 : Nat.Prime 87167130885810049 :=
  row_sound (p:=87167130885810049) (a:=11) (fs:=[(2,7),(3,1),(311,1),(33413,1),(21844679,1)]) ⟨prime_2,prime_3,prime_311,prime_33413,prime_21844679⟩ (by decide +kernel)
private theorem prime_99376399050287147 : Nat.Prime 99376399050287147 :=
  row_sound (p:=99376399050287147) (a:=2) (fs:=[(2,1),(83,1),(598653006327031,1)]) ⟨prime_2,prime_83,prime_598653006327031⟩ (by decide +kernel)
private theorem prime_130135761079911031 : Nat.Prime 130135761079911031 :=
  row_sound (p:=130135761079911031) (a:=6) (fs:=[(2,1),(3,1),(5,1),(159499,1),(27196776799,1)]) ⟨prime_2,prime_3,prime_5,prime_159499,prime_27196776799⟩ (by decide +kernel)
private theorem prime_168800636418893887 : Nat.Prime 168800636418893887 :=
  row_sound (p:=168800636418893887) (a:=5) (fs:=[(2,1),(3,1),(11,1),(131,1),(232409,1),(84005149,1)]) ⟨prime_2,prime_3,prime_11,prime_131,prime_232409,prime_84005149⟩ (by decide +kernel)
private theorem prime_343995227483925491 : Nat.Prime 343995227483925491 :=
  row_sound (p:=343995227483925491) (a:=2) (fs:=[(2,1),(5,1),(11,1),(107,1),(27427,1),(1065608431,1)]) ⟨prime_2,prime_5,prime_11,prime_107,prime_27427,prime_1065608431⟩ (by decide +kernel)
private theorem prime_471482276644333589 : Nat.Prime 471482276644333589 :=
  row_sound (p:=471482276644333589) (a:=2) (fs:=[(2,2),(61,1),(10273,1),(188095435849,1)]) ⟨prime_2,prime_61,prime_10273,prime_188095435849⟩ (by decide +kernel)
private theorem prime_780814563966541943 : Nat.Prime 780814563966541943 :=
  row_sound (p:=780814563966541943) (a:=5) (fs:=[(2,1),(2857,1),(136649381163203,1)]) ⟨prime_2,prime_2857,prime_136649381163203⟩ (by decide +kernel)
private theorem prime_989139388152369379 : Nat.Prime 989139388152369379 :=
  row_sound (p:=989139388152369379) (a:=2) (fs:=[(2,1),(3,1),(1171,1),(140782719634553,1)]) ⟨prime_2,prime_3,prime_1171,prime_140782719634553⟩ (by decide +kernel)
private theorem prime_993763990504433123 : Nat.Prime 993763990504433123 :=
  row_sound (p:=993763990504433123) (a:=5) (fs:=[(2,1),(13,1),(139,1),(191,1),(1667,1),(863626859,1)]) ⟨prime_2,prime_13,prime_139,prime_191,prime_1667,prime_863626859⟩ (by decide +kernel)
private theorem prime_1479438121199763541 : Nat.Prime 1479438121199763541 :=
  row_sound (p:=1479438121199763541) (a:=17) (fs:=[(2,2),(3,1),(5,1),(233,1),(105825330557923,1)]) ⟨prime_2,prime_3,prime_5,prime_233,prime_105825330557923⟩ (by decide +kernel)
private theorem prime_2093247554463495223 : Nat.Prime 2093247554463495223 :=
  row_sound (p:=2093247554463495223) (a:=5) (fs:=[(2,1),(3,1),(13,1),(587,1),(877,1),(32119,1),(1623029,1)]) ⟨prime_2,prime_3,prime_13,prime_587,prime_877,prime_32119,prime_1623029⟩ (by decide +kernel)
private theorem prime_2138752936082266859 : Nat.Prime 2138752936082266859 :=
  row_sound (p:=2138752936082266859) (a:=2) (fs:=[(2,1),(37,1),(43,1),(701,1),(727,1),(1318888297,1)]) ⟨prime_2,prime_37,prime_43,prime_701,prime_727,prime_1318888297⟩ (by decide +kernel)
private theorem prime_3058527514811946383 : Nat.Prime 3058527514811946383 :=
  row_sound (p:=3058527514811946383) (a:=5) (fs:=[(2,1),(149,1),(379009,1),(27079871851,1)]) ⟨prime_2,prime_149,prime_379009,prime_27079871851⟩ (by decide +kernel)
private theorem prime_3783947551011466589 : Nat.Prime 3783947551011466589 :=
  row_sound (p:=3783947551011466589) (a:=2) (fs:=[(2,2),(103,1),(1471,1),(62383,1),(100084993,1)]) ⟨prime_2,prime_103,prime_1471,prime_62383,prime_100084993⟩ (by decide +kernel)
private theorem prime_5223856728838103113 : Nat.Prime 5223856728838103113 :=
  row_sound (p:=5223856728838103113) (a:=5) (fs:=[(2,3),(3,1),(53,1),(4746617,1),(865206863,1)]) ⟨prime_2,prime_3,prime_53,prime_4746617,prime_865206863⟩ (by decide +kernel)
private theorem prime_10540996614078385201 : Nat.Prime 10540996614078385201 :=
  row_sound (p:=10540996614078385201) (a:=7) (fs:=[(2,4),(3,1),(5,2),(16001,1),(548975929321,1)]) ⟨prime_2,prime_3,prime_5,prime_16001,prime_548975929321⟩ (by decide +kernel)
private theorem prime_16397105846595592411 : Nat.Prime 16397105846595592411 :=
  row_sound (p:=16397105846595592411) (a:=13) (fs:=[(2,1),(3,2),(5,1),(81969469,1),(2222657621,1)]) ⟨prime_2,prime_3,prime_5,prime_81969469,prime_2222657621⟩ (by decide +kernel)
private theorem prime_19676527011956855099 : Nat.Prime 19676527011956855099 :=
  row_sound (p:=19676527011956855099) (a:=2) (fs:=[(2,1),(967,1),(10174005693876347,1)]) ⟨prime_2,prime_967,prime_10174005693876347⟩ (by decide +kernel)
private theorem prime_19676527011957096649 : Nat.Prime 19676527011957096649 :=
  row_sound (p:=19676527011957096649) (a:=23) (fs:=[(2,3),(3,2),(19,1),(47,1),(11507543,1),(26593891,1)]) ⟨prime_2,prime_3,prime_19,prime_47,prime_11507543,prime_26593891⟩ (by decide +kernel)
private theorem prime_53663255487155059321 : Nat.Prime 53663255487155059321 :=
  row_sound (p:=53663255487155059321) (a:=19) (fs:=[(2,3),(3,1),(5,1),(157,1),(311,1),(9158739953843,1)]) ⟨prime_2,prime_3,prime_5,prime_157,prime_311,prime_9158739953843⟩ (by decide +kernel)
private theorem prime_53663255487239388643 : Nat.Prime 53663255487239388643 :=
  row_sound (p:=53663255487239388643) (a:=2) (fs:=[(2,1),(3,3),(993763990504433123,1)]) ⟨prime_2,prime_3,prime_993763990504433123⟩ (by decide +kernel)
private theorem prime_59815605792937033087 : Nat.Prime 59815605792937033087 :=
  row_sound (p:=59815605792937033087) (a:=3) (fs:=[(2,1),(3,1),(81899,1),(189887,1),(641046337,1)]) ⟨prime_2,prime_3,prime_81899,prime_189887,prime_641046337⟩ (by decide +kernel)
private theorem prime_98382959287331365523 : Nat.Prime 98382959287331365523 :=
  row_sound (p:=98382959287331365523) (a:=2) (fs:=[(2,1),(29,1),(1087,1),(20355047,1),(76663781,1)]) ⟨prime_2,prime_29,prime_1087,prime_20355047,prime_76663781⟩ (by decide +kernel)
private theorem prime_147573952589676412931 : Nat.Prime 147573952589676412931 :=
  row_sound (p:=147573952589676412931) (a:=2) (fs:=[(2,1),(5,1),(13,1),(397,1),(2113,1),(312709,1),(4327489,1)]) ⟨prime_2,prime_5,prime_13,prime_397,prime_2113,prime_312709,prime_4327489⟩ (by decide +kernel)
private theorem prime_147573952589676413147 : Nat.Prime 147573952589676413147 :=
  row_sound (p:=147573952589676413147) (a:=2) (fs:=[(2,1),(5927,1),(7247,1),(1020353,1),(1683589,1)]) ⟨prime_2,prime_5927,prime_7247,prime_1020353,prime_1683589⟩ (by decide +kernel)
private theorem prime_196765270119568550833 : Nat.Prime 196765270119568550833 :=
  row_sound (p:=196765270119568550833) (a:=5) (fs:=[(2,4),(3,1),(17,1),(59,1),(163,1),(25073714199881,1)]) ⟨prime_2,prime_3,prime_17,prime_59,prime_163,prime_25073714199881⟩ (by decide +kernel)
private theorem prime_196765270120805380853 : Nat.Prime 196765270120805380853 :=
  row_sound (p:=196765270120805380853) (a:=2) (fs:=[(2,2),(11,1),(13,1),(343995227483925491,1)]) ⟨prime_2,prime_11,prime_13,prime_343995227483925491⟩ (by decide +kernel)
private theorem prime_295147905179352826849 : Nat.Prime 295147905179352826849 :=
  row_sound (p:=295147905179352826849) (a:=14) (fs:=[(2,5),(3,1),(13,1),(37,1),(6211,1),(67807,1),(15177049,1)]) ⟨prime_2,prime_3,prime_13,prime_37,prime_6211,prime_67807,prime_15177049⟩ (by decide +kernel)
private theorem prime_590295810358705651609 : Nat.Prime 590295810358705651609 :=
  row_sound (p:=590295810358705651609) (a:=7) (fs:=[(2,3),(3,1),(101,1),(51949,1),(80651,1),(58123283,1)]) ⟨prime_2,prime_3,prime_101,prime_51949,prime_80651,prime_58123283⟩ (by decide +kernel)
private theorem prime_590295810358705651829 : Nat.Prime 590295810358705651829 :=
  row_sound (p:=590295810358705651829) (a:=2) (fs:=[(2,2),(1693,1),(87167130885810049,1)]) ⟨prime_2,prime_1693,prime_87167130885810049⟩ (by decide +kernel)
private theorem prime_590295810358705652381 : Nat.Prime 590295810358705652381 :=
  row_sound (p:=590295810358705652381) (a:=2) (fs:=[(2,2),(5,1),(120097,1),(245757933320027,1)]) ⟨prime_2,prime_5,prime_120097,prime_245757933320027⟩ (by decide +kernel)
private theorem prime_590295810358705652429 : Nat.Prime 590295810358705652429 :=
  row_sound (p:=590295810358705652429) (a:=2) (fs:=[(2,2),(17,1),(2297,1),(3779199277566043,1)]) ⟨prime_2,prime_17,prime_2297,prime_3779199277566043⟩ (by decide +kernel)
private theorem prime_590295810358705653551 : Nat.Prime 590295810358705653551 :=
  row_sound (p:=590295810358705653551) (a:=13) (fs:=[(2,1),(5,2),(17,1),(1009,1),(1818431,1),(378497297,1)]) ⟨prime_2,prime_5,prime_17,prime_1009,prime_1818431,prime_378497297⟩ (by decide +kernel)
private theorem prime_1180591620717411303449 : Nat.Prime 1180591620717411303449 :=
  row_sound (p:=1180591620717411303449) (a:=3) (fs:=[(2,3),(147573952589676412931,1)]) ⟨prime_2,prime_147573952589676412931⟩ (by decide +kernel)
private theorem prime_1180591620717411303491 : Nat.Prime 1180591620717411303491 :=
  row_sound (p:=1180591620717411303491) (a:=2) (fs:=[(2,1),(5,1),(6899749,1),(17110645919401,1)]) ⟨prime_2,prime_5,prime_6899749,prime_17110645919401⟩ (by decide +kernel)
private theorem prime_1180591620717411303503 : Nat.Prime 1180591620717411303503 :=
  row_sound (p:=1180591620717411303503) (a:=5) (fs:=[(2,1),(919,1),(11813,1),(2847167,1),(19097699,1)]) ⟨prime_2,prime_919,prime_11813,prime_2847167,prime_19097699⟩ (by decide +kernel)
private theorem prime_1180591620717411303529 : Nat.Prime 1180591620717411303529 :=
  row_sound (p:=1180591620717411303529) (a:=11) (fs:=[(2,3),(3,1),(107,1),(1907,1),(4001,1),(126223,1),(477361,1)]) ⟨prime_2,prime_3,prime_107,prime_1907,prime_4001,prime_126223,prime_477361⟩ (by decide +kernel)
private theorem prime_1180591620717411303539 : Nat.Prime 1180591620717411303539 :=
  row_sound (p:=1180591620717411303539) (a:=2) (fs:=[(2,1),(113,1),(5223856728838103113,1)]) ⟨prime_2,prime_113,prime_5223856728838103113⟩ (by decide +kernel)
private theorem prime_1180591620717411303613 : Nat.Prime 1180591620717411303613 :=
  row_sound (p:=1180591620717411303613) (a:=2) (fs:=[(2,2),(3,1),(103,1),(617,1),(152777,1),(10133000963,1)]) ⟨prime_2,prime_3,prime_103,prime_617,prime_152777,prime_10133000963⟩ (by decide +kernel)
private theorem prime_1180591620717411303619 : Nat.Prime 1180591620717411303619 :=
  row_sound (p:=1180591620717411303619) (a:=2) (fs:=[(2,1),(3,1),(7,1),(37,1),(23570249,1),(32231796433,1)]) ⟨prime_2,prime_3,prime_7,prime_37,prime_23570249,prime_32231796433⟩ (by decide +kernel)
private theorem prime_1180591620717411303659 : Nat.Prime 1180591620717411303659 :=
  row_sound (p:=1180591620717411303659) (a:=2) (fs:=[(2,1),(590295810358705651829,1)]) ⟨prime_2,prime_590295810358705651829⟩ (by decide +kernel)
private theorem prime_1180591620717411303727 : Nat.Prime 1180591620717411303727 :=
  row_sound (p:=1180591620717411303727) (a:=3) (fs:=[(2,1),(3,1),(13,1),(313,1),(48357156578906009,1)]) ⟨prime_2,prime_3,prime_13,prime_313,prime_48357156578906009⟩ (by decide +kernel)
private theorem prime_1180591620717411303763 : Nat.Prime 1180591620717411303763 :=
  row_sound (p:=1180591620717411303763) (a:=2) (fs:=[(2,1),(3,1),(1019,1),(185579761,1),(1040503753,1)]) ⟨prime_2,prime_3,prime_1019,prime_185579761,prime_1040503753⟩ (by decide +kernel)
private theorem prime_1180591620717411303809 : Nat.Prime 1180591620717411303809 :=
  row_sound (p:=1180591620717411303809) (a:=3) (fs:=[(2,7),(11,1),(271,1),(439,1),(7047956753329,1)]) ⟨prime_2,prime_11,prime_271,prime_439,prime_7047956753329⟩ (by decide +kernel)
private theorem prime_1180591620717411303829 : Nat.Prime 1180591620717411303829 :=
  row_sound (p:=1180591620717411303829) (a:=6) (fs:=[(2,2),(3,1),(7,1),(10253,1),(468803,1),(2924011463,1)]) ⟨prime_2,prime_3,prime_7,prime_10253,prime_468803,prime_2924011463⟩ (by decide +kernel)
private theorem prime_1180591620717411303839 : Nat.Prime 1180591620717411303839 :=
  row_sound (p:=1180591620717411303839) (a:=7) (fs:=[(2,1),(193,1),(3058527514811946383,1)]) ⟨prime_2,prime_193,prime_3058527514811946383⟩ (by decide +kernel)
private theorem prime_1180591620717411303883 : Nat.Prime 1180591620717411303883 :=
  row_sound (p:=1180591620717411303883) (a:=2) (fs:=[(2,1),(3,1),(13,1),(207564997,1),(72920724727,1)]) ⟨prime_2,prime_3,prime_13,prime_207564997,prime_72920724727⟩ (by decide +kernel)
private theorem prime_1180591620717411303911 : Nat.Prime 1180591620717411303911 :=
  row_sound (p:=1180591620717411303911) (a:=11) (fs:=[(2,1),(5,1),(151,1),(1733,1),(451153349937677,1)]) ⟨prime_2,prime_5,prime_151,prime_1733,prime_451153349937677⟩ (by decide +kernel)
private theorem prime_1180591620717411303949 : Nat.Prime 1180591620717411303949 :=
  row_sound (p:=1180591620717411303949) (a:=13) (fs:=[(2,2),(3,2),(53,1),(6133,1),(71167,1),(1417652221,1)]) ⟨prime_2,prime_3,prime_53,prime_6133,prime_71167,prime_1417652221⟩ (by decide +kernel)
private theorem prime_1180591620717411304069 : Nat.Prime 1180591620717411304069 :=
  row_sound (p:=1180591620717411304069) (a:=2) (fs:=[(2,2),(3,1),(43,1),(104849,1),(3370457,1),(6474361,1)]) ⟨prime_2,prime_3,prime_43,prime_104849,prime_3370457,prime_6474361⟩ (by decide +kernel)
private theorem prime_1180591620717411304109 : Nat.Prime 1180591620717411304109 :=
  row_sound (p:=1180591620717411304109) (a:=3) (fs:=[(2,2),(7,1),(17,1),(61,1),(83,1),(489874481000491,1)]) ⟨prime_2,prime_7,prime_17,prime_61,prime_83,prime_489874481000491⟩ (by decide +kernel)
private theorem prime_1180591620717411304117 : Nat.Prime 1180591620717411304117 :=
  row_sound (p:=1180591620717411304117) (a:=5) (fs:=[(2,2),(3,1),(11,1),(13,1),(199,1),(26737,1),(186793,1),(692239,1)]) ⟨prime_2,prime_3,prime_11,prime_13,prime_199,prime_26737,prime_186793,prime_692239⟩ (by decide +kernel)
private theorem prime_1180591620717411304151 : Nat.Prime 1180591620717411304151 :=
  row_sound (p:=1180591620717411304151) (a:=7) (fs:=[(2,1),(5,2),(7,1),(29,1),(13286983,1),(8754014767,1)]) ⟨prime_2,prime_5,prime_7,prime_29,prime_13286983,prime_8754014767⟩ (by decide +kernel)
private theorem prime_1180591620717411304223 : Nat.Prime 1180591620717411304223 :=
  row_sound (p:=1180591620717411304223) (a:=5) (fs:=[(2,1),(173,1),(54101,1),(1919783,1),(32852329,1)]) ⟨prime_2,prime_173,prime_54101,prime_1919783,prime_32852329⟩ (by decide +kernel)
private theorem prime_1180591620717411304313 : Nat.Prime 1180591620717411304313 :=
  row_sound (p:=1180591620717411304313) (a:=3) (fs:=[(2,3),(17,1),(19,1),(127,1),(3597522064056859,1)]) ⟨prime_2,prime_17,prime_19,prime_127,prime_3597522064056859⟩ (by decide +kernel)
private theorem prime_1180591620717411304393 : Nat.Prime 1180591620717411304393 :=
  row_sound (p:=1180591620717411304393) (a:=5) (fs:=[(2,3),(3,1),(2851,1),(17254057358783633,1)]) ⟨prime_2,prime_3,prime_2851,prime_17254057358783633⟩ (by decide +kernel)
private theorem prime_1180591620717411304459 : Nat.Prime 1180591620717411304459 :=
  row_sound (p:=1180591620717411304459) (a:=2) (fs:=[(2,1),(3,1),(7,1),(67751,1),(414891651824999,1)]) ⟨prime_2,prime_3,prime_7,prime_67751,prime_414891651824999⟩ (by decide +kernel)
private theorem prime_1180591620717411304511 : Nat.Prime 1180591620717411304511 :=
  row_sound (p:=1180591620717411304511) (a:=13) (fs:=[(2,1),(5,1),(1075561,1),(109765194230491,1)]) ⟨prime_2,prime_5,prime_1075561,prime_109765194230491⟩ (by decide +kernel)
private theorem prime_1180591620717411304553 : Nat.Prime 1180591620717411304553 :=
  row_sound (p:=1180591620717411304553) (a:=3) (fs:=[(2,3),(49559,1),(2977742742784891,1)]) ⟨prime_2,prime_49559,prime_2977742742784891⟩ (by decide +kernel)
private theorem prime_1180591620717411304723 : Nat.Prime 1180591620717411304723 :=
  row_sound (p:=1180591620717411304723) (a:=3) (fs:=[(2,1),(3,2),(643,1),(2777,1),(129803,1),(282979913,1)]) ⟨prime_2,prime_3,prime_643,prime_2777,prime_129803,prime_282979913⟩ (by decide +kernel)
private theorem prime_1180591620717411304757 : Nat.Prime 1180591620717411304757 :=
  row_sound (p:=1180591620717411304757) (a:=2) (fs:=[(2,2),(31,1),(43,1),(59,1),(73,1),(40787,1),(1260413137,1)]) ⟨prime_2,prime_31,prime_43,prime_59,prime_73,prime_40787,prime_1260413137⟩ (by decide +kernel)
private theorem prime_1180591620717411304763 : Nat.Prime 1180591620717411304763 :=
  row_sound (p:=1180591620717411304763) (a:=2) (fs:=[(2,1),(590295810358705652381,1)]) ⟨prime_2,prime_590295810358705652381⟩ (by decide +kernel)
private theorem prime_1180591620717411304783 : Nat.Prime 1180591620717411304783 :=
  row_sound (p:=1180591620717411304783) (a:=5) (fs:=[(2,1),(3,1),(448229273,1),(438983533589,1)]) ⟨prime_2,prime_3,prime_448229273,prime_438983533589⟩ (by decide +kernel)
private theorem prime_1180591620717411304807 : Nat.Prime 1180591620717411304807 :=
  row_sound (p:=1180591620717411304807) (a:=3) (fs:=[(2,1),(3,1),(19,1),(13679,1),(41893,1),(18071701057,1)]) ⟨prime_2,prime_3,prime_19,prime_13679,prime_41893,prime_18071701057⟩ (by decide +kernel)
private theorem prime_1180591620717411304823 : Nat.Prime 1180591620717411304823 :=
  row_sound (p:=1180591620717411304823) (a:=5) (fs:=[(2,1),(7,1),(17,1),(5493211,1),(903018106279,1)]) ⟨prime_2,prime_7,prime_17,prime_5493211,prime_903018106279⟩ (by decide +kernel)
private theorem prime_1180591620717411304859 : Nat.Prime 1180591620717411304859 :=
  row_sound (p:=1180591620717411304859) (a:=2) (fs:=[(2,1),(590295810358705652429,1)]) ⟨prime_2,prime_590295810358705652429⟩ (by decide +kernel)
private theorem prime_1180591620717411304867 : Nat.Prime 1180591620717411304867 :=
  row_sound (p:=1180591620717411304867) (a:=3) (fs:=[(2,1),(3,2),(398969,1),(164394785993873,1)]) ⟨prime_2,prime_3,prime_398969,prime_164394785993873⟩ (by decide +kernel)
private theorem prime_1180591620717411304937 : Nat.Prime 1180591620717411304937 :=
  row_sound (p:=1180591620717411304937) (a:=3) (fs:=[(2,3),(24083,1),(6127722982588399,1)]) ⟨prime_2,prime_24083,prime_6127722982588399⟩ (by decide +kernel)
private theorem prime_1180591620717411304993 : Nat.Prime 1180591620717411304993 :=
  row_sound (p:=1180591620717411304993) (a:=5) (fs:=[(2,5),(3,2),(17,1),(59,1),(163,1),(25073714199881,1)]) ⟨prime_2,prime_3,prime_17,prime_59,prime_163,prime_25073714199881⟩ (by decide +kernel)
private theorem prime_1180591620717411304999 : Nat.Prime 1180591620717411304999 :=
  row_sound (p:=1180591620717411304999) (a:=3) (fs:=[(2,1),(3,1),(196765270119568550833,1)]) ⟨prime_2,prime_3,prime_196765270119568550833⟩ (by decide +kernel)
private theorem prime_1180591620717411305027 : Nat.Prime 1180591620717411305027 :=
  row_sound (p:=1180591620717411305027) (a:=2) (fs:=[(2,1),(13,1),(17,1),(107,1),(467,1),(129707,1),(412110191,1)]) ⟨prime_2,prime_13,prime_17,prime_107,prime_467,prime_129707,prime_412110191⟩ (by decide +kernel)
private theorem prime_1180591620717411305063 : Nat.Prime 1180591620717411305063 :=
  row_sound (p:=1180591620717411305063) (a:=10) (fs:=[(2,1),(11,1),(53663255487155059321,1)]) ⟨prime_2,prime_11,prime_53663255487155059321⟩ (by decide +kernel)
private theorem prime_1180591620717411305177 : Nat.Prime 1180591620717411305177 :=
  row_sound (p:=1180591620717411305177) (a:=3) (fs:=[(2,3),(147573952589676413147,1)]) ⟨prime_2,prime_147573952589676413147⟩ (by decide +kernel)
private theorem prime_1180591620717411305219 : Nat.Prime 1180591620717411305219 :=
  row_sound (p:=1180591620717411305219) (a:=2) (fs:=[(2,1),(2161340663,1),(273115580743,1)]) ⟨prime_2,prime_2161340663,prime_273115580743⟩ (by decide +kernel)
private theorem prime_1180591620717411305251 : Nat.Prime 1180591620717411305251 :=
  row_sound (p:=1180591620717411305251) (a:=26) (fs:=[(2,1),(3,1),(5,3),(491,1),(11597,1),(17837,1),(15498493,1)]) ⟨prime_2,prime_3,prime_5,prime_491,prime_11597,prime_17837,prime_15498493⟩ (by decide +kernel)
private theorem prime_1180591620717411305449 : Nat.Prime 1180591620717411305449 :=
  row_sound (p:=1180591620717411305449) (a:=11) (fs:=[(2,3),(3,1),(751,1),(65501088588404977,1)]) ⟨prime_2,prime_3,prime_751,prime_65501088588404977⟩ (by decide +kernel)
private theorem prime_1180591620717411305497 : Nat.Prime 1180591620717411305497 :=
  row_sound (p:=1180591620717411305497) (a:=5) (fs:=[(2,3),(3,3),(234526403,1),(23305273427,1)]) ⟨prime_2,prime_3,prime_234526403,prime_23305273427⟩ (by decide +kernel)
private theorem prime_1180591620717411305521 : Nat.Prime 1180591620717411305521 :=
  row_sound (p:=1180591620717411305521) (a:=7) (fs:=[(2,4),(3,1),(5,1),(13,2),(277,1),(3257,1),(21013,1),(1535381,1)]) ⟨prime_2,prime_3,prime_5,prime_13,prime_277,prime_3257,prime_21013,prime_1535381⟩ (by decide +kernel)
private theorem prime_1180591620717411305527 : Nat.Prime 1180591620717411305527 :=
  row_sound (p:=1180591620717411305527) (a:=3) (fs:=[(2,1),(3,1),(2361809,1),(83311254262969,1)]) ⟨prime_2,prime_3,prime_2361809,prime_83311254262969⟩ (by decide +kernel)
private theorem prime_1180591620717411305617 : Nat.Prime 1180591620717411305617 :=
  row_sound (p:=1180591620717411305617) (a:=5) (fs:=[(2,4),(3,1),(23,1),(37,1),(43,1),(701,1),(727,1),(1318888297,1)]) ⟨prime_2,prime_3,prime_23,prime_37,prime_43,prime_701,prime_727,prime_1318888297⟩ (by decide +kernel)
private theorem prime_1180591620717411305677 : Nat.Prime 1180591620717411305677 :=
  row_sound (p:=1180591620717411305677) (a:=2) (fs:=[(2,2),(3,2),(7,1),(13,1),(181,1),(1991027362430621,1)]) ⟨prime_2,prime_3,prime_7,prime_13,prime_181,prime_1991027362430621⟩ (by decide +kernel)
private theorem prime_1180591620717411305713 : Nat.Prime 1180591620717411305713 :=
  row_sound (p:=1180591620717411305713) (a:=5) (fs:=[(2,4),(3,3),(1619,1),(1687987012898639,1)]) ⟨prime_2,prime_3,prime_1619,prime_1687987012898639⟩ (by decide +kernel)
private theorem prime_1180591620717411305719 : Nat.Prime 1180591620717411305719 :=
  row_sound (p:=1180591620717411305719) (a:=3) (fs:=[(2,1),(3,1),(7,1),(19,1),(1479438121199763541,1)]) ⟨prime_2,prime_3,prime_7,prime_19,prime_1479438121199763541⟩ (by decide +kernel)
private theorem prime_1180591620717411305747 : Nat.Prime 1180591620717411305747 :=
  row_sound (p:=1180591620717411305747) (a:=2) (fs:=[(2,1),(7,3),(317,1),(61253,1),(88631674511,1)]) ⟨prime_2,prime_7,prime_317,prime_61253,prime_88631674511⟩ (by decide +kernel)
private theorem prime_1180591620717411305773 : Nat.Prime 1180591620717411305773 :=
  row_sound (p:=1180591620717411305773) (a:=2) (fs:=[(2,2),(3,1),(47,1),(2093247554463495223,1)]) ⟨prime_2,prime_3,prime_47,prime_2093247554463495223⟩ (by decide +kernel)
private theorem prime_1180591620717411305833 : Nat.Prime 1180591620717411305833 :=
  row_sound (p:=1180591620717411305833) (a:=10) (fs:=[(2,3),(3,1),(11,1),(13,1),(19,1),(29,1),(3221,1),(193825134331,1)]) ⟨prime_2,prime_3,prime_11,prime_13,prime_19,prime_29,prime_3221,prime_193825134331⟩ (by decide +kernel)
private theorem prime_1180591620717411305899 : Nat.Prime 1180591620717411305899 :=
  row_sound (p:=1180591620717411305899) (a:=2) (fs:=[(2,1),(3,1),(11,1),(2903,1),(15461,1),(398539291991,1)]) ⟨prime_2,prime_3,prime_11,prime_2903,prime_15461,prime_398539291991⟩ (by decide +kernel)
private theorem prime_1180591620717411305939 : Nat.Prime 1180591620717411305939 :=
  row_sound (p:=1180591620717411305939) (a:=2) (fs:=[(2,1),(23,1),(61,1),(733,1),(573994928387431,1)]) ⟨prime_2,prime_23,prime_61,prime_733,prime_573994928387431⟩ (by decide +kernel)
private theorem prime_1180591620717411305941 : Nat.Prime 1180591620717411305941 :=
  row_sound (p:=1180591620717411305941) (a:=2) (fs:=[(2,2),(3,1),(5,1),(19676527011956855099,1)]) ⟨prime_2,prime_3,prime_5,prime_19676527011956855099⟩ (by decide +kernel)
private theorem prime_1180591620717411305951 : Nat.Prime 1180591620717411305951 :=
  row_sound (p:=1180591620717411305951) (a:=7) (fs:=[(2,1),(5,2),(249881,1),(3537559,1),(26711161,1)]) ⟨prime_2,prime_5,prime_249881,prime_3537559,prime_26711161⟩ (by decide +kernel)
private theorem prime_1180591620717411305993 : Nat.Prime 1180591620717411305993 :=
  row_sound (p:=1180591620717411305993) (a:=3) (fs:=[(2,3),(337,1),(431,1),(991,1),(1025247889537,1)]) ⟨prime_2,prime_337,prime_431,prime_991,prime_1025247889537⟩ (by decide +kernel)
private theorem prime_1180591620717411306073 : Nat.Prime 1180591620717411306073 :=
  row_sound (p:=1180591620717411306073) (a:=5) (fs:=[(2,3),(3,2),(1059661583,1),(15473907997,1)]) ⟨prime_2,prime_3,prime_1059661583,prime_15473907997⟩ (by decide +kernel)
private theorem prime_1180591620717411306169 : Nat.Prime 1180591620717411306169 :=
  row_sound (p:=1180591620717411306169) (a:=11) (fs:=[(2,3),(3,1),(23,1),(2138752936082266859,1)]) ⟨prime_2,prime_3,prime_23,prime_2138752936082266859⟩ (by decide +kernel)
private theorem prime_1180591620717411306211 : Nat.Prime 1180591620717411306211 :=
  row_sound (p:=1180591620717411306211) (a:=3) (fs:=[(2,1),(3,1),(5,1),(151057,1),(260517910615951,1)]) ⟨prime_2,prime_3,prime_5,prime_151057,prime_260517910615951⟩ (by decide +kernel)
private theorem prime_1180591620717411306277 : Nat.Prime 1180591620717411306277 :=
  row_sound (p:=1180591620717411306277) (a:=2) (fs:=[(2,2),(3,1),(739,1),(907,1),(146779946469251,1)]) ⟨prime_2,prime_3,prime_739,prime_907,prime_146779946469251⟩ (by decide +kernel)
private theorem prime_1180591620717411306311 : Nat.Prime 1180591620717411306311 :=
  row_sound (p:=1180591620717411306311) (a:=17) (fs:=[(2,1),(5,1),(97,1),(107,1),(29173,1),(389908849793,1)]) ⟨prime_2,prime_5,prime_97,prime_107,prime_29173,prime_389908849793⟩ (by decide +kernel)
private theorem prime_1180591620717411306323 : Nat.Prime 1180591620717411306323 :=
  row_sound (p:=1180591620717411306323) (a:=2) (fs:=[(2,1),(79,1),(6473,1),(1154348658319183,1)]) ⟨prime_2,prime_79,prime_6473,prime_1154348658319183⟩ (by decide +kernel)
private theorem prime_1180591620717411306353 : Nat.Prime 1180591620717411306353 :=
  row_sound (p:=1180591620717411306353) (a:=3) (fs:=[(2,4),(13,1),(17,1),(23,1),(593,1),(23801,1),(1028512813,1)]) ⟨prime_2,prime_13,prime_17,prime_23,prime_593,prime_23801,prime_1028512813⟩ (by decide +kernel)
private theorem prime_1180591620717411306359 : Nat.Prime 1180591620717411306359 :=
  row_sound (p:=1180591620717411306359) (a:=7) (fs:=[(2,1),(2957148071,1),(199616588749,1)]) ⟨prime_2,prime_2957148071,prime_199616588749⟩ (by decide +kernel)
private theorem prime_1180591620717411306361 : Nat.Prime 1180591620717411306361 :=
  row_sound (p:=1180591620717411306361) (a:=7) (fs:=[(2,3),(3,3),(5,1),(11,1),(99376399050287147,1)]) ⟨prime_2,prime_3,prime_5,prime_11,prime_99376399050287147⟩ (by decide +kernel)
private theorem prime_1180591620717411306379 : Nat.Prime 1180591620717411306379 :=
  row_sound (p:=1180591620717411306379) (a:=10) (fs:=[(2,1),(3,2),(13,1),(1498027,1),(3367938853171,1)]) ⟨prime_2,prime_3,prime_13,prime_1498027,prime_3367938853171⟩ (by decide +kernel)
private theorem prime_1180591620717411306517 : Nat.Prime 1180591620717411306517 :=
  row_sound (p:=1180591620717411306517) (a:=17) (fs:=[(2,2),(3,1),(7,1),(19,1),(1999,1),(370044552576229,1)]) ⟨prime_2,prime_3,prime_7,prime_19,prime_1999,prime_370044552576229⟩ (by decide +kernel)
private theorem prime_1180591620717411306577 : Nat.Prime 1180591620717411306577 :=
  row_sound (p:=1180591620717411306577) (a:=5) (fs:=[(2,4),(3,5),(30875629,1),(9834620963,1)]) ⟨prime_2,prime_3,prime_30875629,prime_9834620963⟩ (by decide +kernel)
private theorem prime_1180591620717411306583 : Nat.Prime 1180591620717411306583 :=
  row_sound (p:=1180591620717411306583) (a:=3) (fs:=[(2,1),(3,1),(23,1),(41,1),(2323379,1),(89808345101,1)]) ⟨prime_2,prime_3,prime_23,prime_41,prime_2323379,prime_89808345101⟩ (by decide +kernel)
private theorem prime_1180591620717411306587 : Nat.Prime 1180591620717411306587 :=
  row_sound (p:=1180591620717411306587) (a:=5) (fs:=[(2,1),(7,1),(13,1),(29,1),(179,1),(829,1),(1507380001157,1)]) ⟨prime_2,prime_7,prime_13,prime_29,prime_179,prime_829,prime_1507380001157⟩ (by decide +kernel)
private theorem prime_1180591620717411306739 : Nat.Prime 1180591620717411306739 :=
  row_sound (p:=1180591620717411306739) (a:=2) (fs:=[(2,1),(3,4),(107,1),(68108435486178107,1)]) ⟨prime_2,prime_3,prime_107,prime_68108435486178107⟩ (by decide +kernel)
private theorem prime_1180591620717411306769 : Nat.Prime 1180591620717411306769 :=
  row_sound (p:=1180591620717411306769) (a:=22) (fs:=[(2,4),(3,1),(7,1),(13,1),(4783,1),(1628591,1),(34698017,1)]) ⟨prime_2,prime_3,prime_7,prime_13,prime_4783,prime_1628591,prime_34698017⟩ (by decide +kernel)
private theorem prime_1180591620717411306773 : Nat.Prime 1180591620717411306773 :=
  row_sound (p:=1180591620717411306773) (a:=2) (fs:=[(2,2),(261977,1),(1126617623605709,1)]) ⟨prime_2,prime_261977,prime_1126617623605709⟩ (by decide +kernel)
private theorem prime_1180591620717411306797 : Nat.Prime 1180591620717411306797 :=
  row_sound (p:=1180591620717411306797) (a:=5) (fs:=[(2,2),(7,1),(79,1),(9397,1),(1025417,1),(55389167,1)]) ⟨prime_2,prime_7,prime_79,prime_9397,prime_1025417,prime_55389167⟩ (by decide +kernel)
private theorem prime_1180591620717411306827 : Nat.Prime 1180591620717411306827 :=
  row_sound (p:=1180591620717411306827) (a:=2) (fs:=[(2,1),(17939,1),(32905725534238567,1)]) ⟨prime_2,prime_17939,prime_32905725534238567⟩ (by decide +kernel)
private theorem prime_1180591620717411306841 : Nat.Prime 1180591620717411306841 :=
  row_sound (p:=1180591620717411306841) (a:=7) (fs:=[(2,3),(3,1),(5,1),(110824667,1),(88773228671,1)]) ⟨prime_2,prime_3,prime_5,prime_110824667,prime_88773228671⟩ (by decide +kernel)
private theorem prime_1180591620717411306857 : Nat.Prime 1180591620717411306857 :=
  row_sound (p:=1180591620717411306857) (a:=3) (fs:=[(2,3),(313,1),(471482276644333589,1)]) ⟨prime_2,prime_313,prime_471482276644333589⟩ (by decide +kernel)
private theorem prime_1180591620717411306883 : Nat.Prime 1180591620717411306883 :=
  row_sound (p:=1180591620717411306883) (a:=2) (fs:=[(2,1),(3,2),(80167,1),(27498131,1),(29752837,1)]) ⟨prime_2,prime_3,prime_80167,prime_27498131,prime_29752837⟩ (by decide +kernel)
private theorem prime_1180591620717411307087 : Nat.Prime 1180591620717411307087 :=
  row_sound (p:=1180591620717411307087) (a:=3) (fs:=[(2,1),(3,1),(11,1),(19,1),(97,1),(17989,1),(539539697273,1)]) ⟨prime_2,prime_3,prime_11,prime_19,prime_97,prime_17989,prime_539539697273⟩ (by decide +kernel)
private theorem prime_1180591620717411307103 : Nat.Prime 1180591620717411307103 :=
  row_sound (p:=1180591620717411307103) (a:=5) (fs:=[(2,1),(590295810358705653551,1)]) ⟨prime_2,prime_590295810358705653551⟩ (by decide +kernel)
private theorem prime_1180591620717411307247 : Nat.Prime 1180591620717411307247 :=
  row_sound (p:=1180591620717411307247) (a:=5) (fs:=[(2,1),(1063,1),(309437039,1),(1794585439,1)]) ⟨prime_2,prime_1063,prime_309437039,prime_1794585439⟩ (by decide +kernel)
private theorem prime_1180591620717411307343 : Nat.Prime 1180591620717411307343 :=
  row_sound (p:=1180591620717411307343) (a:=5) (fs:=[(2,1),(7,1),(1907,1),(47917,1),(922850491687,1)]) ⟨prime_2,prime_7,prime_1907,prime_47917,prime_922850491687⟩ (by decide +kernel)
private theorem prime_1180591620717411307373 : Nat.Prime 1180591620717411307373 :=
  row_sound (p:=1180591620717411307373) (a:=2) (fs:=[(2,2),(11,1),(17,1),(1297,1),(1216909054541137,1)]) ⟨prime_2,prime_11,prime_17,prime_1297,prime_1216909054541137⟩ (by decide +kernel)
private theorem prime_1180591620717411307397 : Nat.Prime 1180591620717411307397 :=
  row_sound (p:=1180591620717411307397) (a:=2) (fs:=[(2,2),(295147905179352826849,1)]) ⟨prime_2,prime_295147905179352826849⟩ (by decide +kernel)
private theorem prime_1180591620717411307439 : Nat.Prime 1180591620717411307439 :=
  row_sound (p:=1180591620717411307439) (a:=11) (fs:=[(2,1),(11,1),(107209,1),(500548046219581,1)]) ⟨prime_2,prime_11,prime_107209,prime_500548046219581⟩ (by decide +kernel)
private theorem prime_1180591620717411307441 : Nat.Prime 1180591620717411307441 :=
  row_sound (p:=1180591620717411307441) (a:=29) (fs:=[(2,4),(3,3),(5,1),(7,1),(17,1),(4593026846862011,1)]) ⟨prime_2,prime_3,prime_5,prime_7,prime_17,prime_4593026846862011⟩ (by decide +kernel)
private theorem prime_1180591620717411307477 : Nat.Prime 1180591620717411307477 :=
  row_sound (p:=1180591620717411307477) (a:=2) (fs:=[(2,2),(3,2),(4062388949,1),(8072642009,1)]) ⟨prime_2,prime_3,prime_4062388949,prime_8072642009⟩ (by decide +kernel)
private theorem prime_1180591620717411307579 : Nat.Prime 1180591620717411307579 :=
  row_sound (p:=1180591620717411307579) (a:=2) (fs:=[(2,1),(3,1),(536542549,1),(366728175587,1)]) ⟨prime_2,prime_3,prime_536542549,prime_366728175587⟩ (by decide +kernel)
private theorem prime_1180591620717411307609 : Nat.Prime 1180591620717411307609 :=
  row_sound (p:=1180591620717411307609) (a:=22) (fs:=[(2,3),(3,1),(7,2),(31,1),(4831,1),(6703376976553,1)]) ⟨prime_2,prime_3,prime_7,prime_31,prime_4831,prime_6703376976553⟩ (by decide +kernel)
private theorem prime_1180591620717411307649 : Nat.Prime 1180591620717411307649 :=
  row_sound (p:=1180591620717411307649) (a:=3) (fs:=[(2,7),(41,1),(131,1),(317,1),(1511,1),(3585179033,1)]) ⟨prime_2,prime_41,prime_131,prime_317,prime_1511,prime_3585179033⟩ (by decide +kernel)
private theorem prime_1180591620717411307703 : Nat.Prime 1180591620717411307703 :=
  row_sound (p:=1180591620717411307703) (a:=5) (fs:=[(2,1),(11,1),(109,1),(761,1),(941,1),(17351,1),(39623399,1)]) ⟨prime_2,prime_11,prime_109,prime_761,prime_941,prime_17351,prime_39623399⟩ (by decide +kernel)
private theorem prime_1180591620717411311317 : Nat.Prime 1180591620717411311317 :=
  row_sound (p:=1180591620717411311317) (a:=2) (fs:=[(2,2),(3,1),(17,1),(131,1),(359,1),(102059,1),(1205736689,1)]) ⟨prime_2,prime_3,prime_17,prime_131,prime_359,prime_102059,prime_1205736689⟩ (by decide +kernel)
private theorem prime_1180591620717411318457 : Nat.Prime 1180591620717411318457 :=
  row_sound (p:=1180591620717411318457) (a:=7) (fs:=[(2,3),(3,3),(17,2),(18912463487078869,1)]) ⟨prime_2,prime_3,prime_17,prime_18912463487078869⟩ (by decide +kernel)
private theorem prime_1180591620717411332723 : Nat.Prime 1180591620717411332723 :=
  row_sound (p:=1180591620717411332723) (a:=2) (fs:=[(2,1),(59,1),(4957,1),(741809,1),(2720862983,1)]) ⟨prime_2,prime_59,prime_4957,prime_741809,prime_2720862983⟩ (by decide +kernel)
private theorem prime_1180591620717411361049 : Nat.Prime 1180591620717411361049 :=
  row_sound (p:=1180591620717411361049) (a:=3) (fs:=[(2,3),(29,1),(419,1),(12145004739500981,1)]) ⟨prime_2,prime_29,prime_419,prime_12145004739500981⟩ (by decide +kernel)
private theorem prime_1180591620717411417817 : Nat.Prime 1180591620717411417817 :=
  row_sound (p:=1180591620717411417817) (a:=10) (fs:=[(2,3),(3,3),(7,1),(780814563966541943,1)]) ⟨prime_2,prime_3,prime_7,prime_780814563966541943⟩ (by decide +kernel)
private theorem prime_1180591620717411531169 : Nat.Prime 1180591620717411531169 :=
  row_sound (p:=1180591620717411531169) (a:=13) (fs:=[(2,5),(3,1),(37,1),(135049,1),(2461134603691,1)]) ⟨prime_2,prime_3,prime_37,prime_135049,prime_2461134603691⟩ (by decide +kernel)
private theorem prime_1180591620717411757669 : Nat.Prime 1180591620717411757669 :=
  row_sound (p:=1180591620717411757669) (a:=2) (fs:=[(2,2),(3,1),(11,1),(17,1),(67,1),(7852393252437091,1)]) ⟨prime_2,prime_3,prime_11,prime_17,prime_67,prime_7852393252437091⟩ (by decide +kernel)
private theorem prime_1180591620717412210651 : Nat.Prime 1180591620717412210651 :=
  row_sound (p:=1180591620717412210651) (a:=2) (fs:=[(2,1),(3,1),(5,2),(7,1),(17,1),(19,2),(1721,1),(106456799089,1)]) ⟨prime_2,prime_3,prime_5,prime_7,prime_17,prime_19,prime_1721,prime_106456799089⟩ (by decide +kernel)
private theorem prime_1180591620717413116571 : Nat.Prime 1180591620717413116571 :=
  row_sound (p:=1180591620717413116571) (a:=6) (fs:=[(2,1),(5,1),(19,1),(101,1),(173,1),(355613810395411,1)]) ⟨prime_2,prime_5,prime_19,prime_101,prime_173,prime_355613810395411⟩ (by decide +kernel)
private theorem prime_1180591620717414928349 : Nat.Prime 1180591620717414928349 :=
  row_sound (p:=1180591620717414928349) (a:=2) (fs:=[(2,2),(7573,1),(23327,1),(1670755344197,1)]) ⟨prime_2,prime_7573,prime_23327,prime_1670755344197⟩ (by decide +kernel)
private theorem prime_1180591620717418551877 : Nat.Prime 1180591620717418551877 :=
  row_sound (p:=1180591620717418551877) (a:=2) (fs:=[(2,2),(3,1),(13,1),(12647,1),(13619,1),(43938209947,1)]) ⟨prime_2,prime_3,prime_13,prime_12647,prime_13619,prime_43938209947⟩ (by decide +kernel)
private theorem prime_1180591620717425798941 : Nat.Prime 1180591620717425798941 :=
  row_sound (p:=1180591620717425798941) (a:=2) (fs:=[(2,2),(3,1),(5,1),(19676527011957096649,1)]) ⟨prime_2,prime_3,prime_5,prime_19676527011957096649⟩ (by decide +kernel)
private theorem prime_1180591620717440293051 : Nat.Prime 1180591620717440293051 :=
  row_sound (p:=1180591620717440293051) (a:=10) (fs:=[(2,1),(3,1),(5,2),(13,1),(653,1),(927154058756383,1)]) ⟨prime_2,prime_3,prime_5,prime_13,prime_653,prime_927154058756383⟩ (by decide +kernel)
private theorem prime_1180591620717469281329 : Nat.Prime 1180591620717469281329 :=
  row_sound (p:=1180591620717469281329) (a:=3) (fs:=[(2,4),(7,1),(31,1),(36017,1),(9440879274347,1)]) ⟨prime_2,prime_7,prime_31,prime_36017,prime_9440879274347⟩ (by decide +kernel)
private theorem prime_1180591620717527257817 : Nat.Prime 1180591620717527257817 :=
  row_sound (p:=1180591620717527257817) (a:=3) (fs:=[(2,3),(19,1),(23,1),(79127149,1),(4267787179,1)]) ⟨prime_2,prime_19,prime_23,prime_79127149,prime_4267787179⟩ (by decide +kernel)
private theorem prime_1180591620717643210663 : Nat.Prime 1180591620717643210663 :=
  row_sound (p:=1180591620717643210663) (a:=3) (fs:=[(2,1),(3,1),(17,1),(52596787,1),(220059595163,1)]) ⟨prime_2,prime_3,prime_17,prime_52596787,prime_220059595163⟩ (by decide +kernel)
private theorem prime_1180591620717875116271 : Nat.Prime 1180591620717875116271 :=
  row_sound (p:=1180591620717875116271) (a:=22) (fs:=[(2,1),(5,1),(13,1),(79,1),(181903,1),(567997,1),(1112611,1)]) ⟨prime_2,prime_5,prime_13,prime_79,prime_181903,prime_567997,prime_1112611⟩ (by decide +kernel)
private theorem prime_1180591620718338927607 : Nat.Prime 1180591620718338927607 :=
  row_sound (p:=1180591620718338927607) (a:=3) (fs:=[(2,1),(3,1),(3271,1),(2522603,1),(23846189677,1)]) ⟨prime_2,prime_3,prime_3271,prime_2522603,prime_23846189677⟩ (by decide +kernel)
private theorem prime_1180591620719266550147 : Nat.Prime 1180591620719266550147 :=
  row_sound (p:=1180591620719266550147) (a:=5) (fs:=[(2,1),(11,1),(53663255487239388643,1)]) ⟨prime_2,prime_11,prime_53663255487239388643⟩ (by decide +kernel)
private theorem prime_1180591620721121795071 : Nat.Prime 1180591620721121795071 :=
  row_sound (p:=1180591620721121795071) (a:=3) (fs:=[(2,1),(3,1),(5,1),(79,1),(2819,1),(176708025666869,1)]) ⟨prime_2,prime_3,prime_5,prime_79,prime_2819,prime_176708025666869⟩ (by decide +kernel)
private theorem prime_1180591620724832285119 : Nat.Prime 1180591620724832285119 :=
  row_sound (p:=1180591620724832285119) (a:=3) (fs:=[(2,1),(3,1),(196765270120805380853,1)]) ⟨prime_2,prime_3,prime_196765270120805380853⟩ (by decide +kernel)
private theorem prime_1180591620732253264729 : Nat.Prime 1180591620732253264729 :=
  row_sound (p:=1180591620732253264729) (a:=7) (fs:=[(2,3),(3,1),(137,1),(17627,1),(3441019,1),(5919737,1)]) ⟨prime_2,prime_3,prime_137,prime_17627,prime_3441019,prime_5919737⟩ (by decide +kernel)
private theorem prime_1180591620747095223983 : Nat.Prime 1180591620747095223983 :=
  row_sound (p:=1180591620747095223983) (a:=5) (fs:=[(2,1),(7,1),(5011,1),(673573,1),(24984035471,1)]) ⟨prime_2,prime_7,prime_5011,prime_673573,prime_24984035471⟩ (by decide +kernel)
private theorem prime_1180591620776779142513 : Nat.Prime 1180591620776779142513 :=
  row_sound (p:=1180591620776779142513) (a:=5) (fs:=[(2,4),(7,1),(10540996614078385201,1)]) ⟨prime_2,prime_7,prime_10540996614078385201⟩ (by decide +kernel)
private theorem prime_1180591620836146979633 : Nat.Prime 1180591620836146979633 :=
  row_sound (p:=1180591620836146979633) (a:=3) (fs:=[(2,4),(61,1),(67,1),(7499,1),(2407530083279,1)]) ⟨prime_2,prime_61,prime_67,prime_7499,prime_2407530083279⟩ (by decide +kernel)
private theorem prime_1180591620954882653593 : Nat.Prime 1180591620954882653593 :=
  row_sound (p:=1180591620954882653593) (a:=5) (fs:=[(2,3),(3,2),(16397105846595592411,1)]) ⟨prime_2,prime_3,prime_16397105846595592411⟩ (by decide +kernel)
private theorem prime_1180591621192354001647 : Nat.Prime 1180591621192354001647 :=
  row_sound (p:=1180591621192354001647) (a:=3) (fs:=[(2,1),(3,1),(47,1),(569,1),(7357636398262187,1)]) ⟨prime_2,prime_3,prime_47,prime_569,prime_7357636398262187⟩ (by decide +kernel)
private theorem prime_1180591621667296697611 : Nat.Prime 1180591621667296697611 :=
  row_sound (p:=1180591621667296697611) (a:=7) (fs:=[(2,1),(3,2),(5,1),(29,1),(37,1),(97,1),(607,1),(207633316087,1)]) ⟨prime_2,prime_3,prime_5,prime_29,prime_37,prime_97,prime_607,prime_207633316087⟩ (by decide +kernel)
private theorem prime_1180591622617182089467 : Nat.Prime 1180591622617182089467 :=
  row_sound (p:=1180591622617182089467) (a:=2) (fs:=[(2,1),(3,1),(1547131,1),(127180743218381,1)]) ⟨prime_2,prime_3,prime_1547131,prime_127180743218381⟩ (by decide +kernel)
private theorem prime_1180591624516952873233 : Nat.Prime 1180591624516952873233 :=
  row_sound (p:=1180591624516952873233) (a:=5) (fs:=[(2,4),(3,4),(7,1),(130135761079911031,1)]) ⟨prime_2,prime_3,prime_7,prime_130135761079911031⟩ (by decide +kernel)
private theorem prime_1180591628316494440763 : Nat.Prime 1180591628316494440763 :=
  row_sound (p:=1180591628316494440763) (a:=2) (fs:=[(2,1),(104128993,1),(5668890067517,1)]) ⟨prime_2,prime_104128993,prime_5668890067517⟩ (by decide +kernel)
private theorem prime_1180591635915577575769 : Nat.Prime 1180591635915577575769 :=
  row_sound (p:=1180591635915577575769) (a:=11) (fs:=[(2,3),(3,1),(13,1),(3783947551011466589,1)]) ⟨prime_2,prime_3,prime_13,prime_3783947551011466589⟩ (by decide +kernel)
private theorem prime_1180591651113743845679 : Nat.Prime 1180591651113743845679 :=
  row_sound (p:=1180591651113743845679) (a:=31) (fs:=[(2,1),(13,1),(269,1),(168800636418893887,1)]) ⟨prime_2,prime_13,prime_269,prime_168800636418893887⟩ (by decide +kernel)
private theorem prime_1180591681510076385463 : Nat.Prime 1180591681510076385463 :=
  row_sound (p:=1180591681510076385463) (a:=5) (fs:=[(2,1),(3,1),(11,1),(37,1),(1877,1),(2677,1),(96214696759,1)]) ⟨prime_2,prime_3,prime_11,prime_37,prime_1877,prime_2677,prime_96214696759⟩ (by decide +kernel)
private theorem prime_1180591742302741464893 : Nat.Prime 1180591742302741464893 :=
  row_sound (p:=1180591742302741464893) (a:=2) (fs:=[(2,2),(7,3),(17,1),(313373,1),(161523283021,1)]) ⟨prime_2,prime_7,prime_17,prime_313373,prime_161523283021⟩ (by decide +kernel)
private theorem prime_1180591863888071623717 : Nat.Prime 1180591863888071623717 :=
  row_sound (p:=1180591863888071623717) (a:=2) (fs:=[(2,2),(3,2),(7,1),(13,1),(47,1),(1437301,1),(5334703753,1)]) ⟨prime_2,prime_3,prime_7,prime_13,prime_47,prime_1437301,prime_5334703753⟩ (by decide +kernel)
private theorem prime_1180592107058731941281 : Nat.Prime 1180592107058731941281 :=
  row_sound (p:=1180592107058731941281) (a:=6) (fs:=[(2,5),(5,1),(7,1),(19,2),(373,1),(487,1),(16074477229,1)]) ⟨prime_2,prime_5,prime_7,prime_19,prime_373,prime_487,prime_16074477229⟩ (by decide +kernel)
private theorem prime_1180592593400052576251 : Nat.Prime 1180592593400052576251 :=
  row_sound (p:=1180592593400052576251) (a:=2) (fs:=[(2,1),(5,4),(13,1),(1891333,1),(38413040909,1)]) ⟨prime_2,prime_5,prime_13,prime_1891333,prime_38413040909⟩ (by decide +kernel)
private theorem prime_1180593566082693846289 : Nat.Prime 1180593566082693846289 :=
  row_sound (p:=1180593566082693846289) (a:=7) (fs:=[(2,4),(3,2),(769,1),(7079,1),(1506050962127,1)]) ⟨prime_2,prime_3,prime_769,prime_7079,prime_1506050962127⟩ (by decide +kernel)
private theorem prime_1180595511447976386277 : Nat.Prime 1180595511447976386277 :=
  row_sound (p:=1180595511447976386277) (a:=2) (fs:=[(2,2),(3,1),(98382959287331365523,1)]) ⟨prime_2,prime_3,prime_98382959287331365523⟩ (by decide +kernel)
private theorem prime_1180599402178541466211 : Nat.Prime 1180599402178541466211 :=
  row_sound (p:=1180599402178541466211) (a:=10) (fs:=[(2,1),(3,1),(5,1),(62801,1),(626635139662607,1)]) ⟨prime_2,prime_3,prime_5,prime_62801,prime_626635139662607⟩ (by decide +kernel)
private theorem prime_1180607183639671626193 : Nat.Prime 1180607183639671626193 :=
  row_sound (p:=1180607183639671626193) (a:=15) (fs:=[(2,4),(3,1),(688763,1),(4431023,1),(8059171,1)]) ⟨prime_2,prime_3,prime_688763,prime_4431023,prime_8059171⟩ (by decide +kernel)
private theorem prime_1180622746561931945933 : Nat.Prime 1180622746561931945933 :=
  row_sound (p:=1180622746561931945933) (a:=2) (fs:=[(2,2),(11,1),(461,1),(63241,1),(518509,1),(1775017,1)]) ⟨prime_2,prime_11,prime_461,prime_63241,prime_518509,prime_1775017⟩ (by decide +kernel)
private theorem prime_1180653872406452585257 : Nat.Prime 1180653872406452585257 :=
  row_sound (p:=1180653872406452585257) (a:=10) (fs:=[(2,3),(3,1),(2905459,1),(16931545532141,1)]) ⟨prime_2,prime_3,prime_2905459,prime_16931545532141⟩ (by decide +kernel)
private theorem prime_1180716124095493863959 : Nat.Prime 1180716124095493863959 :=
  row_sound (p:=1180716124095493863959) (a:=7) (fs:=[(2,1),(10939,1),(13229,1),(33889,1),(120379381,1)]) ⟨prime_2,prime_10939,prime_13229,prime_33889,prime_120379381⟩ (by decide +kernel)
private theorem prime_1180840627473576421481 : Nat.Prime 1180840627473576421481 :=
  row_sound (p:=1180840627473576421481) (a:=3) (fs:=[(2,3),(5,1),(797,1),(9241549,1),(4008004529,1)]) ⟨prime_2,prime_5,prime_797,prime_9241549,prime_4008004529⟩ (by decide +kernel)
private theorem prime_1181089634229741536221 : Nat.Prime 1181089634229741536221 :=
  row_sound (p:=1181089634229741536221) (a:=2) (fs:=[(2,2),(3,1),(5,1),(359353,1),(54778524840929,1)]) ⟨prime_2,prime_3,prime_5,prime_359353,prime_54778524840929⟩ (by decide +kernel)
private theorem prime_1181587647742071765719 : Nat.Prime 1181587647742071765719 :=
  row_sound (p:=1181587647742071765719) (a:=17) (fs:=[(2,1),(3270697,1),(5437567,1),(33219341,1)]) ⟨prime_2,prime_3270697,prime_5437567,prime_33219341⟩ (by decide +kernel)
private theorem prime_1182583674766732224683 : Nat.Prime 1182583674766732224683 :=
  row_sound (p:=1182583674766732224683) (a:=2) (fs:=[(2,1),(29,1),(137,1),(193352479,1),(769721423,1)]) ⟨prime_2,prime_29,prime_137,prime_193352479,prime_769721423⟩ (by decide +kernel)
private theorem prime_1184575728816053142599 : Nat.Prime 1184575728816053142599 :=
  row_sound (p:=1184575728816053142599) (a:=7) (fs:=[(2,1),(41,1),(505877,1),(28556438567807,1)]) ⟨prime_2,prime_41,prime_505877,prime_28556438567807⟩ (by decide +kernel)
private theorem prime_1188559836914694978263 : Nat.Prime 1188559836914694978263 :=
  row_sound (p:=1188559836914694978263) (a:=5) (fs:=[(2,1),(97,1),(257,1),(23838899212056139,1)]) ⟨prime_2,prime_97,prime_257,prime_23838899212056139⟩ (by decide +kernel)
private theorem prime_1196528053111978649743 : Nat.Prime 1196528053111978649743 :=
  row_sound (p:=1196528053111978649743) (a:=3) (fs:=[(2,1),(3,2),(3833,1),(41413039,1),(418768937,1)]) ⟨prime_2,prime_3,prime_3833,prime_41413039,prime_418768937⟩ (by decide +kernel)
private theorem prime_1212464485506545992753 : Nat.Prime 1212464485506545992753 :=
  row_sound (p:=1212464485506545992753) (a:=5) (fs:=[(2,4),(3,1),(83,1),(199,1),(5170553,1),(295773749,1)]) ⟨prime_2,prime_3,prime_83,prime_199,prime_5170553,prime_295773749⟩ (by decide +kernel)
private theorem prime_1244337350295680678783 : Nat.Prime 1244337350295680678783 :=
  row_sound (p:=1244337350295680678783) (a:=5) (fs:=[(2,1),(17,1),(37,1),(989139388152369379,1)]) ⟨prime_2,prime_17,prime_37,prime_989139388152369379⟩ (by decide +kernel)
private theorem prime_1308083079873950050511 : Nat.Prime 1308083079873950050511 :=
  row_sound (p:=1308083079873950050511) (a:=7) (fs:=[(2,1),(5,1),(7,1),(431,1),(1667,1),(26009045719009,1)]) ⟨prime_2,prime_5,prime_7,prime_431,prime_1667,prime_26009045719009⟩ (by decide +kernel)
private theorem prime_1435574539030488794089 : Nat.Prime 1435574539030488794089 :=
  row_sound (p:=1435574539030488794089) (a:=14) (fs:=[(2,3),(3,1),(59815605792937033087,1)]) ⟨prime_2,prime_3,prime_59815605792937033087⟩ (by decide +kernel)
private theorem prime_1690557457343566280983 : Nat.Prime 1690557457343566280983 :=
  row_sound (p:=1690557457343566280983) (a:=5) (fs:=[(2,1),(3,1),(19,1),(101,1),(193,1),(239,1),(821,1),(3877085189,1)]) ⟨prime_2,prime_3,prime_19,prime_101,prime_193,prime_239,prime_821,prime_3877085189⟩ (by decide +kernel)
private theorem prime_2200523293969721254579 : Nat.Prime 2200523293969721254579 :=
  row_sound (p:=2200523293969721254579) (a:=2) (fs:=[(2,1),(3,1),(11,1),(29,1),(127,1),(1607,1),(19571,1),(287840183,1)]) ⟨prime_2,prime_3,prime_11,prime_29,prime_127,prime_1607,prime_19571,prime_287840183⟩ (by decide +kernel)
private theorem prime_2361183241434822606383 : Nat.Prime 2361183241434822606383 :=
  row_sound (p:=2361183241434822606383) (a:=5) (fs:=[(2,1),(7,1),(19,1),(42589549,1),(208422698423,1)]) ⟨prime_2,prime_7,prime_19,prime_42589549,prime_208422698423⟩ (by decide +kernel)
private theorem prime_2361183241434822606407 : Nat.Prime 2361183241434822606407 :=
  row_sound (p:=2361183241434822606407) (a:=5) (fs:=[(2,1),(11,1),(3989,1),(26905618193609957,1)]) ⟨prime_2,prime_11,prime_3989,prime_26905618193609957⟩ (by decide +kernel)
private theorem prime_2361183241434822606413 : Nat.Prime 2361183241434822606413 :=
  row_sound (p:=2361183241434822606413) (a:=2) (fs:=[(2,2),(13,1),(31,1),(53,1),(97,1),(284916139244861,1)]) ⟨prime_2,prime_13,prime_31,prime_53,prime_97,prime_284916139244861⟩ (by decide +kernel)
private theorem prime_2361183241434822606437 : Nat.Prime 2361183241434822606437 :=
  row_sound (p:=2361183241434822606437) (a:=2) (fs:=[(2,2),(590295810358705651609,1)]) ⟨prime_2,prime_590295810358705651609⟩ (by decide +kernel)
private theorem prime_2361183241434822606523 : Nat.Prime 2361183241434822606523 :=
  row_sound (p:=2361183241434822606523) (a:=2) (fs:=[(2,1),(3,1),(7,1),(41,1),(98181059,1),(13965896939,1)]) ⟨prime_2,prime_3,prime_7,prime_41,prime_98181059,prime_13965896939⟩ (by decide +kernel)
private theorem prime_2361183241434822606617 : Nat.Prime 2361183241434822606617 :=
  row_sound (p:=2361183241434822606617) (a:=3) (fs:=[(2,3),(709,1),(185123,1),(2248708131661,1)]) ⟨prime_2,prime_709,prime_185123,prime_2248708131661⟩ (by decide +kernel)

private def primeBlock_0 : List {p : ℕ // p.Prime} :=
  [⟨521, prime_521⟩, ⟨523, prime_523⟩, ⟨541, prime_541⟩, ⟨547, prime_547⟩, ⟨557, prime_557⟩, ⟨563, prime_563⟩, ⟨569, prime_569⟩, ⟨571, prime_571⟩, ⟨577, prime_577⟩, ⟨587, prime_587⟩, ⟨593, prime_593⟩, ⟨599, prime_599⟩, ⟨601, prime_601⟩, ⟨607, prime_607⟩, ⟨613, prime_613⟩, ⟨617, prime_617⟩, ⟨619, prime_619⟩, ⟨631, prime_631⟩, ⟨641, prime_641⟩, ⟨643, prime_643⟩, ⟨647, prime_647⟩, ⟨653, prime_653⟩, ⟨659, prime_659⟩, ⟨661, prime_661⟩, ⟨673, prime_673⟩, ⟨677, prime_677⟩, ⟨727, prime_727⟩, ⟨859, prime_859⟩, ⟨971, prime_971⟩, ⟨977, prime_977⟩]

private def primeBlock_1 : List {p : ℕ // p.Prime} :=
  [⟨983, prime_983⟩, ⟨991, prime_991⟩, ⟨997, prime_997⟩, ⟨1009, prime_1009⟩, ⟨1013, prime_1013⟩, ⟨1019, prime_1019⟩, ⟨1021, prime_1021⟩, ⟨16411, prime_16411⟩, ⟨16417, prime_16417⟩, ⟨16421, prime_16421⟩, ⟨16427, prime_16427⟩, ⟨16433, prime_16433⟩, ⟨16447, prime_16447⟩, ⟨16451, prime_16451⟩, ⟨16453, prime_16453⟩, ⟨16477, prime_16477⟩, ⟨16481, prime_16481⟩, ⟨16487, prime_16487⟩, ⟨16493, prime_16493⟩, ⟨16519, prime_16519⟩, ⟨16529, prime_16529⟩, ⟨16547, prime_16547⟩, ⟨16553, prime_16553⟩, ⟨16561, prime_16561⟩, ⟨16567, prime_16567⟩, ⟨16573, prime_16573⟩, ⟨16603, prime_16603⟩, ⟨16607, prime_16607⟩, ⟨16619, prime_16619⟩, ⟨16631, prime_16631⟩]

private def primeBlock_2 : List {p : ℕ // p.Prime} :=
  [⟨16633, prime_16633⟩, ⟨16649, prime_16649⟩, ⟨16651, prime_16651⟩, ⟨16657, prime_16657⟩, ⟨16661, prime_16661⟩, ⟨16673, prime_16673⟩, ⟨16691, prime_16691⟩, ⟨16787, prime_16787⟩, ⟨17041, prime_17041⟩, ⟨17519, prime_17519⟩, ⟨18493, prime_18493⟩, ⟨20443, prime_20443⟩, ⟨24281, prime_24281⟩, ⟨31991, prime_31991⟩, ⟨32693, prime_32693⟩, ⟨32707, prime_32707⟩, ⟨32713, prime_32713⟩, ⟨32717, prime_32717⟩, ⟨32719, prime_32719⟩, ⟨32749, prime_32749⟩, ⟨268435459, prime_268435459⟩, ⟨268435463, prime_268435463⟩, ⟨268435493, prime_268435493⟩, ⟨268435523, prime_268435523⟩, ⟨268435537, prime_268435537⟩, ⟨268435561, prime_268435561⟩, ⟨268435577, prime_268435577⟩, ⟨268435579, prime_268435579⟩, ⟨268435597, prime_268435597⟩, ⟨268435631, prime_268435631⟩]

private def primeBlock_3 : List {p : ℕ // p.Prime} :=
  [⟨268435639, prime_268435639⟩, ⟨268435649, prime_268435649⟩, ⟨268435669, prime_268435669⟩, ⟨268435697, prime_268435697⟩, ⟨268435711, prime_268435711⟩, ⟨268435723, prime_268435723⟩, ⟨268435747, prime_268435747⟩, ⟨268435751, prime_268435751⟩, ⟨268435757, prime_268435757⟩, ⟨268435813, prime_268435813⟩, ⟨268435823, prime_268435823⟩, ⟨268435873, prime_268435873⟩, ⟨268435879, prime_268435879⟩, ⟨268435889, prime_268435889⟩, ⟨268435961, prime_268435961⟩, ⟨268435987, prime_268435987⟩, ⟨268436011, prime_268436011⟩, ⟨268436041, prime_268436041⟩, ⟨268436053, prime_268436053⟩, ⟨268436071, prime_268436071⟩, ⟨268436081, prime_268436081⟩, ⟨268436087, prime_268436087⟩, ⟨268436089, prime_268436089⟩, ⟨268436141, prime_268436141⟩, ⟨268436167, prime_268436167⟩, ⟨268436177, prime_268436177⟩, ⟨268436191, prime_268436191⟩, ⟨268436219, prime_268436219⟩, ⟨268436249, prime_268436249⟩, ⟨268436261, prime_268436261⟩]

private def primeBlock_4 : List {p : ℕ // p.Prime} :=
  [⟨268436263, prime_268436263⟩, ⟨268436269, prime_268436269⟩, ⟨268436279, prime_268436279⟩, ⟨268436281, prime_268436281⟩, ⟨268436291, prime_268436291⟩, ⟨268436327, prime_268436327⟩, ⟨268436759, prime_268436759⟩, ⟨268437781, prime_268437781⟩, ⟨268439851, prime_268439851⟩, ⟨268443841, prime_268443841⟩, ⟨268451809, prime_268451809⟩, ⟨268467809, prime_268467809⟩, ⟨268499681, prime_268499681⟩, ⟨268563401, prime_268563401⟩, ⟨268690819, prime_268690819⟩, ⟨268945597, prime_268945597⟩, ⟨269455177, prime_269455177⟩, ⟨270474289, prime_270474289⟩, ⟨272512501, prime_272512501⟩, ⟨276588919, prime_276588919⟩, ⟨284741797, prime_284741797⟩, ⟨301047443, prime_301047443⟩, ⟨333658771, prime_333658771⟩, ⟨398881381, prime_398881381⟩, ⟨529326619, prime_529326619⟩, ⟨536870837, prime_536870837⟩, ⟨536870839, prime_536870839⟩, ⟨536870849, prime_536870849⟩, ⟨536870869, prime_536870869⟩, ⟨536870879, prime_536870879⟩]

private def primeBlock_5 : List {p : ℕ // p.Prime} :=
  [⟨536870909, prime_536870909⟩, ⟨1180591620717411303449, prime_1180591620717411303449⟩, ⟨1180591620717411303491, prime_1180591620717411303491⟩, ⟨1180591620717411303503, prime_1180591620717411303503⟩, ⟨1180591620717411303529, prime_1180591620717411303529⟩, ⟨1180591620717411303539, prime_1180591620717411303539⟩, ⟨1180591620717411303613, prime_1180591620717411303613⟩, ⟨1180591620717411303619, prime_1180591620717411303619⟩, ⟨1180591620717411303659, prime_1180591620717411303659⟩, ⟨1180591620717411303727, prime_1180591620717411303727⟩, ⟨1180591620717411303763, prime_1180591620717411303763⟩, ⟨1180591620717411303809, prime_1180591620717411303809⟩, ⟨1180591620717411303829, prime_1180591620717411303829⟩, ⟨1180591620717411303839, prime_1180591620717411303839⟩, ⟨1180591620717411303883, prime_1180591620717411303883⟩, ⟨1180591620717411303911, prime_1180591620717411303911⟩, ⟨1180591620717411303949, prime_1180591620717411303949⟩, ⟨1180591620717411304069, prime_1180591620717411304069⟩, ⟨1180591620717411304109, prime_1180591620717411304109⟩, ⟨1180591620717411304117, prime_1180591620717411304117⟩, ⟨1180591620717411304151, prime_1180591620717411304151⟩, ⟨1180591620717411304223, prime_1180591620717411304223⟩, ⟨1180591620717411304313, prime_1180591620717411304313⟩, ⟨1180591620717411304393, prime_1180591620717411304393⟩, ⟨1180591620717411304459, prime_1180591620717411304459⟩, ⟨1180591620717411304511, prime_1180591620717411304511⟩, ⟨1180591620717411304553, prime_1180591620717411304553⟩, ⟨1180591620717411304723, prime_1180591620717411304723⟩, ⟨1180591620717411304757, prime_1180591620717411304757⟩, ⟨1180591620717411304763, prime_1180591620717411304763⟩]

private def primeBlock_6 : List {p : ℕ // p.Prime} :=
  [⟨1180591620717411304783, prime_1180591620717411304783⟩, ⟨1180591620717411304807, prime_1180591620717411304807⟩, ⟨1180591620717411304823, prime_1180591620717411304823⟩, ⟨1180591620717411304859, prime_1180591620717411304859⟩, ⟨1180591620717411304867, prime_1180591620717411304867⟩, ⟨1180591620717411304937, prime_1180591620717411304937⟩, ⟨1180591620717411304993, prime_1180591620717411304993⟩, ⟨1180591620717411304999, prime_1180591620717411304999⟩, ⟨1180591620717411305027, prime_1180591620717411305027⟩, ⟨1180591620717411305063, prime_1180591620717411305063⟩, ⟨1180591620717411305177, prime_1180591620717411305177⟩, ⟨1180591620717411305219, prime_1180591620717411305219⟩, ⟨1180591620717411305251, prime_1180591620717411305251⟩, ⟨1180591620717411305449, prime_1180591620717411305449⟩, ⟨1180591620717411305497, prime_1180591620717411305497⟩, ⟨1180591620717411305521, prime_1180591620717411305521⟩, ⟨1180591620717411305527, prime_1180591620717411305527⟩, ⟨1180591620717411305617, prime_1180591620717411305617⟩, ⟨1180591620717411305677, prime_1180591620717411305677⟩, ⟨1180591620717411305713, prime_1180591620717411305713⟩, ⟨1180591620717411305719, prime_1180591620717411305719⟩, ⟨1180591620717411305747, prime_1180591620717411305747⟩, ⟨1180591620717411305773, prime_1180591620717411305773⟩, ⟨1180591620717411305833, prime_1180591620717411305833⟩, ⟨1180591620717411305899, prime_1180591620717411305899⟩, ⟨1180591620717411305939, prime_1180591620717411305939⟩, ⟨1180591620717411305941, prime_1180591620717411305941⟩, ⟨1180591620717411305951, prime_1180591620717411305951⟩, ⟨1180591620717411305993, prime_1180591620717411305993⟩, ⟨1180591620717411306073, prime_1180591620717411306073⟩]

private def primeBlock_7 : List {p : ℕ // p.Prime} :=
  [⟨1180591620717411306169, prime_1180591620717411306169⟩, ⟨1180591620717411306211, prime_1180591620717411306211⟩, ⟨1180591620717411306277, prime_1180591620717411306277⟩, ⟨1180591620717411306311, prime_1180591620717411306311⟩, ⟨1180591620717411306323, prime_1180591620717411306323⟩, ⟨1180591620717411306353, prime_1180591620717411306353⟩, ⟨1180591620717411306359, prime_1180591620717411306359⟩, ⟨1180591620717411306361, prime_1180591620717411306361⟩, ⟨1180591620717411306379, prime_1180591620717411306379⟩, ⟨1180591620717411306517, prime_1180591620717411306517⟩, ⟨1180591620717411306577, prime_1180591620717411306577⟩, ⟨1180591620717411306583, prime_1180591620717411306583⟩, ⟨1180591620717411306587, prime_1180591620717411306587⟩, ⟨1180591620717411306739, prime_1180591620717411306739⟩, ⟨1180591620717411306769, prime_1180591620717411306769⟩, ⟨1180591620717411306773, prime_1180591620717411306773⟩, ⟨1180591620717411306797, prime_1180591620717411306797⟩, ⟨1180591620717411306827, prime_1180591620717411306827⟩, ⟨1180591620717411306841, prime_1180591620717411306841⟩, ⟨1180591620717411306857, prime_1180591620717411306857⟩, ⟨1180591620717411306883, prime_1180591620717411306883⟩, ⟨1180591620717411307087, prime_1180591620717411307087⟩, ⟨1180591620717411307103, prime_1180591620717411307103⟩, ⟨1180591620717411307247, prime_1180591620717411307247⟩, ⟨1180591620717411307343, prime_1180591620717411307343⟩, ⟨1180591620717411307373, prime_1180591620717411307373⟩, ⟨1180591620717411307397, prime_1180591620717411307397⟩, ⟨1180591620717411307439, prime_1180591620717411307439⟩, ⟨1180591620717411307441, prime_1180591620717411307441⟩, ⟨1180591620717411307477, prime_1180591620717411307477⟩]

private def primeBlock_8 : List {p : ℕ // p.Prime} :=
  [⟨1180591620717411307579, prime_1180591620717411307579⟩, ⟨1180591620717411307609, prime_1180591620717411307609⟩, ⟨1180591620717411307649, prime_1180591620717411307649⟩, ⟨1180591620717411307703, prime_1180591620717411307703⟩, ⟨1180591620717411311317, prime_1180591620717411311317⟩, ⟨1180591620717411318457, prime_1180591620717411318457⟩, ⟨1180591620717411332723, prime_1180591620717411332723⟩, ⟨1180591620717411361049, prime_1180591620717411361049⟩, ⟨1180591620717411417817, prime_1180591620717411417817⟩, ⟨1180591620717411531169, prime_1180591620717411531169⟩, ⟨1180591620717411757669, prime_1180591620717411757669⟩, ⟨1180591620717412210651, prime_1180591620717412210651⟩, ⟨1180591620717413116571, prime_1180591620717413116571⟩, ⟨1180591620717414928349, prime_1180591620717414928349⟩, ⟨1180591620717418551877, prime_1180591620717418551877⟩, ⟨1180591620717425798941, prime_1180591620717425798941⟩, ⟨1180591620717440293051, prime_1180591620717440293051⟩, ⟨1180591620717469281329, prime_1180591620717469281329⟩, ⟨1180591620717527257817, prime_1180591620717527257817⟩, ⟨1180591620717643210663, prime_1180591620717643210663⟩, ⟨1180591620717875116271, prime_1180591620717875116271⟩, ⟨1180591620718338927607, prime_1180591620718338927607⟩, ⟨1180591620719266550147, prime_1180591620719266550147⟩, ⟨1180591620721121795071, prime_1180591620721121795071⟩, ⟨1180591620724832285119, prime_1180591620724832285119⟩, ⟨1180591620732253264729, prime_1180591620732253264729⟩, ⟨1180591620747095223983, prime_1180591620747095223983⟩, ⟨1180591620776779142513, prime_1180591620776779142513⟩, ⟨1180591620836146979633, prime_1180591620836146979633⟩, ⟨1180591620954882653593, prime_1180591620954882653593⟩]

private def primeBlock_9 : List {p : ℕ // p.Prime} :=
  [⟨1180591621192354001647, prime_1180591621192354001647⟩, ⟨1180591621667296697611, prime_1180591621667296697611⟩, ⟨1180591622617182089467, prime_1180591622617182089467⟩, ⟨1180591624516952873233, prime_1180591624516952873233⟩, ⟨1180591628316494440763, prime_1180591628316494440763⟩, ⟨1180591635915577575769, prime_1180591635915577575769⟩, ⟨1180591651113743845679, prime_1180591651113743845679⟩, ⟨1180591681510076385463, prime_1180591681510076385463⟩, ⟨1180591742302741464893, prime_1180591742302741464893⟩, ⟨1180591863888071623717, prime_1180591863888071623717⟩, ⟨1180592107058731941281, prime_1180592107058731941281⟩, ⟨1180592593400052576251, prime_1180592593400052576251⟩, ⟨1180593566082693846289, prime_1180593566082693846289⟩, ⟨1180595511447976386277, prime_1180595511447976386277⟩, ⟨1180599402178541466211, prime_1180599402178541466211⟩, ⟨1180607183639671626193, prime_1180607183639671626193⟩, ⟨1180622746561931945933, prime_1180622746561931945933⟩, ⟨1180653872406452585257, prime_1180653872406452585257⟩, ⟨1180716124095493863959, prime_1180716124095493863959⟩, ⟨1180840627473576421481, prime_1180840627473576421481⟩, ⟨1181089634229741536221, prime_1181089634229741536221⟩, ⟨1181587647742071765719, prime_1181587647742071765719⟩, ⟨1182583674766732224683, prime_1182583674766732224683⟩, ⟨1184575728816053142599, prime_1184575728816053142599⟩, ⟨1188559836914694978263, prime_1188559836914694978263⟩, ⟨1196528053111978649743, prime_1196528053111978649743⟩, ⟨1212464485506545992753, prime_1212464485506545992753⟩, ⟨1244337350295680678783, prime_1244337350295680678783⟩, ⟨1308083079873950050511, prime_1308083079873950050511⟩, ⟨1435574539030488794089, prime_1435574539030488794089⟩]

private def primeBlock_10 : List {p : ℕ // p.Prime} :=
  [⟨1690557457343566280983, prime_1690557457343566280983⟩, ⟨2200523293969721254579, prime_2200523293969721254579⟩, ⟨2361183241434822606383, prime_2361183241434822606383⟩, ⟨2361183241434822606407, prime_2361183241434822606407⟩, ⟨2361183241434822606413, prime_2361183241434822606413⟩, ⟨2361183241434822606437, prime_2361183241434822606437⟩, ⟨2361183241434822606523, prime_2361183241434822606523⟩, ⟨2361183241434822606617, prime_2361183241434822606617⟩]

private def primeEntries := primeBlock_0 ++ primeBlock_1 ++ primeBlock_2 ++ primeBlock_3 ++ primeBlock_4 ++ primeBlock_5 ++ primeBlock_6 ++ primeBlock_7 ++ primeBlock_8 ++ primeBlock_9 ++ primeBlock_10

def certifiedPrimes := primeEntries.map Subtype.val

theorem certified_prime {p : ℕ} (hp : p ∈ certifiedPrimes) : p.Prime := by
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
  exact q.property

end A167485

namespace A167485

private def stage9 : SeedStage := ⟨9,677,[
  (673,971),(659,977),(653,983),
  (647,991),(643,997),(641,1009),
  (631,1013),(617,1019),(613,1021),
  (607,859),(601,727),(599,661),
  (587,619),(577,593),(557,563),
  (541,547),(569,571),(521,523)]⟩

private def stage14 : SeedStage := ⟨14,16691,[
  (16673,32693),(16661,32707),(16657,32713),
  (16649,32717),(16633,32719),(16631,32749),
  (16619,31991),(16607,24281),(16603,20443),
  (16567,18493),(16561,17519),(16553,17041),
  (16547,16787),(16529,16651),(16519,16573),
  (16411,16447),(16481,16493),(16477,16487),
  (16427,16433),(16417,16421),(16451,16453)]⟩

private def stage28 : SeedStage := ⟨28,268436327,[
  (268436291,536870837),(268436281,536870839),(268436279,536870849),
  (268436269,536870869),(268436263,536870879),(268436261,536870909),
  (268436249,529326619),(268436191,398881381),(268436177,333658771),
  (268436167,301047443),(268436141,284741797),(268436089,276588919),
  (268436087,272512501),(268436081,270474289),(268436071,269455177),
  (268436053,268945597),(268436041,268690819),(268436011,268563401),
  (268435987,268499681),(268435961,268467809),(268435889,268451809),
  (268435879,268443841),(268435873,268439851),(268435813,268437781),
  (268435747,268436759),(268435723,268436219),(268435493,268435751),
  (268435711,268435823),(268435697,268435757),(268435561,268435597),
  (268435649,268435669),(268435523,268435537),(268435631,268435639),
  (268435459,268435463),(268435577,268435579)]⟩

private def stage70 : SeedStage := ⟨70,1180591620717411307649,[
  (1180591620717411307609,2361183241434822606383),(1180591620717411307579,2361183241434822606407),(1180591620717411307477,2361183241434822606413),
  (1180591620717411307441,2361183241434822606437),(1180591620717411307439,2361183241434822606523),(1180591620717411307397,2361183241434822606617),
  (1180591620717411307373,2200523293969721254579),(1180591620717411307343,1690557457343566280983),(1180591620717411307247,1435574539030488794089),
  (1180591620717411307103,1308083079873950050511),(1180591620717411307087,1244337350295680678783),(1180591620717411306883,1212464485506545992753),
  (1180591620717411306857,1196528053111978649743),(1180591620717411306841,1188559836914694978263),(1180591620717411306827,1184575728816053142599),
  (1180591620717411306797,1182583674766732224683),(1180591620717411306773,1181587647742071765719),(1180591620717411306769,1181089634229741536221),
  (1180591620717411306739,1180840627473576421481),(1180591620717411306587,1180716124095493863959),(1180591620717411306583,1180653872406452585257),
  (1180591620717411306577,1180622746561931945933),(1180591620717411306517,1180607183639671626193),(1180591620717411306379,1180599402178541466211),
  (1180591620717411306353,1180595511447976386277),(1180591620717411306323,1180593566082693846289),(1180591620717411306311,1180592593400052576251),
  (1180591620717411306277,1180592107058731941281),(1180591620717411306211,1180591863888071623717),(1180591620717411306169,1180591742302741464893),
  (1180591620717411306073,1180591681510076385463),(1180591620717411305993,1180591651113743845679),(1180591620717411305951,1180591635915577575769),
  (1180591620717411305833,1180591628316494440763),(1180591620717411305773,1180591624516952873233),(1180591620717411305747,1180591622617182089467),
  (1180591620717411305719,1180591621667296697611),(1180591620717411305713,1180591621192354001647),(1180591620717411305677,1180591620954882653593),
  (1180591620717411305617,1180591620836146979633),(1180591620717411305527,1180591620776779142513),(1180591620717411305521,1180591620747095223983),
  (1180591620717411305497,1180591620732253264729),(1180591620717411305449,1180591620724832285119),(1180591620717411305251,1180591620721121795071),
  (1180591620717411305219,1180591620719266550147),(1180591620717411305177,1180591620718338927607),(1180591620717411305063,1180591620717875116271),
  (1180591620717411305027,1180591620717643210663),(1180591620717411304993,1180591620717527257817),(1180591620717411304937,1180591620717469281329),
  (1180591620717411304867,1180591620717440293051),(1180591620717411304859,1180591620717425798941),(1180591620717411304823,1180591620717418551877),
  (1180591620717411304807,1180591620717414928349),(1180591620717411304783,1180591620717413116571),(1180591620717411304763,1180591620717412210651),
  (1180591620717411304757,1180591620717411757669),(1180591620717411304723,1180591620717411531169),(1180591620717411304553,1180591620717411417817),
  (1180591620717411304459,1180591620717411361049),(1180591620717411304393,1180591620717411332723),(1180591620717411304313,1180591620717411318457),
  (1180591620717411304223,1180591620717411311317),(1180591620717411304151,1180591620717411307703),(1180591620717411304117,1180591620717411305899),
  (1180591620717411304109,1180591620717411304999),(1180591620717411304069,1180591620717411304511),(1180591620717411303449,1180591620717411303659),
  (1180591620717411303883,1180591620717411303949),(1180591620717411303829,1180591620717411303911),(1180591620717411303727,1180591620717411303763),
  (1180591620717411303809,1180591620717411303839),(1180591620717411303529,1180591620717411303539),(1180591620717411303491,1180591620717411303503),
  (1180591620717411303613,1180591620717411303619),(1180591620717411306359,1180591620717411306361),(1180591620717411305939,1180591620717411305941)]⟩

private lemma certified_stage (s : SeedStage) (h : s.entries.all (fun p => decide (p ∈ certifiedPrimes))=true)
    (valid : s.valid=true) (n : ℕ) (hl : s.lo ≤ n) (hu : n ≤ s.hi) : PrimeSupported n :=
  seed_stage_covers s valid (fun p hp => certified_prime (of_decide_eq_true (List.all_eq_true.mp h p hp))) n hl hu

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem finite_bridge_cover {n : ℕ} (hn : 11614 ≤ n) (hu : n ≤ 2^256+1) : PrimeSupported n := by
  have low9 : stage9.lo ≤ n := (by decide : stage9.lo ≤ 11614).trans hn
  by_cases h9 : n ≤ stage9.hi
  · exact certified_stage stage9 (by decide +kernel) (by decide +kernel) n low9 h9
  have low14 : stage14.lo ≤ n := (by decide : stage14.lo ≤ stage9.hi+1).trans (by omega)
  by_cases h14 : n ≤ stage14.hi
  · exact certified_stage stage14 (by decide +kernel) (by decide +kernel) n low14 h14
  have low28 : stage28.lo ≤ n := (by decide : stage28.lo ≤ stage14.hi+1).trans (by omega)
  by_cases h28 : n ≤ stage28.hi
  · exact certified_stage stage28 (by decide +kernel) (by decide +kernel) n low28 h28
  have low70 : stage70.lo ≤ n := (by decide : stage70.lo ≤ stage28.hi+1).trans (by omega)
  exact certified_stage stage70 (by decide +kernel) (by decide +kernel) n low70 (hu.trans (by decide))

end A167485

namespace A167485

private theorem prefix_at_cutoff (T : ℕ) (xs : List ℕ) (hs : xs.Pairwise (· ≤ ·)) :
    ∃ j, xs.take j = xs.filter (fun x => decide (x ≤ T)) := by
  induction xs with
  | nil => exact ⟨0, rfl⟩
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.pairwise_cons.mp hs
    by_cases h : x ≤ T
    · obtain ⟨j, hj⟩ := ih hxs
      exact ⟨j + 1, by simp [h, hj]⟩
    · have hn : xs.filter (fun y => decide (y ≤ T)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro y hy
        simpa using (show ¬ y ≤ T from fun hyT => h ((hx y hy).trans hyT))
      exact ⟨0, by simp [h, hn]⟩

/-- Distinct primes in a short interval are precisely the nonunit divisors of
their product up to its upper endpoint. Thus every one of their subset sums,
augmented by one, is an initial divisor sum. -/
theorem initial_of_prime_sum {b T : ℕ} (S : Finset ℕ) (hT : T < b ^ 2)
    (hS : ∀ p ∈ S, p.Prime ∧ b ≤ p ∧ p ≤ T) :
    ∃ m : ℕ, 0 < m ∧ OMA.S_oeis_a167485.IsInitialDivisorSum m (1 + ∑ p ∈ S, p) := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨q, hq⟩
  · exact ⟨1, by decide, 1, by simp⟩
  have h1T := (hS q hq).1.one_lt.le.trans (hS q hq).2.2
  let m := ∏ p ∈ S, p
  have hm : 0 < m := Finset.prod_pos (fun p hp => (hS p hp).1.pos)
  have hfactor {p : ℕ} (hp : p.Prime) (hd : p ∣ m) : p ∈ S := by
    obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff id).mp hd
    have he : p = q := (Nat.prime_dvd_prime_iff_eq hp (hS q hq).1).mp hpq
    simpa [he] using hq
  have hdivs : m.divisors.filter (· ≤ T) = insert 1 S := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hx, hxT⟩
      by_cases h1 : x = 1
      · exact Or.inl h1
      right
      have hxm := (Nat.mem_divisors.mp hx).1
      by_cases hp : x.Prime
      · exact hfactor hp hxm
      have hf := hfactor (Nat.minFac_prime h1) ((Nat.minFac_dvd x).trans hxm)
      have hmin := (hS _ hf).2.1
      have hsq := Nat.minFac_sq_le_self (Nat.pos_of_mem_divisors hx) hp
      exact False.elim ((not_lt_of_ge ((Nat.pow_le_pow_left hmin 2).trans hsq))
        (hxT.trans_lt hT))
    · rintro (rfl | hx)
      · exact ⟨Nat.one_mem_divisors.mpr hm.ne', h1T⟩
      · exact ⟨Nat.mem_divisors.mpr ⟨Finset.dvd_prod_of_mem id hx, hm.ne'⟩, (hS x hx).2.2⟩
  have h1 : 1 ∉ S := fun h => Nat.not_prime_one (hS 1 h).1
  let xs := m.divisors.sort (· ≤ ·)
  obtain ⟨j, hj⟩ := prefix_at_cutoff T xs (Finset.pairwise_sort ..)
  refine ⟨m, hm, j, ?_⟩
  change (xs.take j).sum = _
  rw [hj]
  have hn : xs.Nodup := Finset.sort_nodup ..
  have hf := List.sum_toFinset id (hn.filter (fun x => decide (x ≤ T)))
  simp only [List.map_id] at hf
  rw [← hf, List.toFinset_filter]
  simp [xs, Finset.sort_toFinset, hdivs, Finset.sum_insert, h1]

private theorem excluded_prefix_sums {m : ℕ} (hm : 0 < m) (xs : List ℕ)
    (hs : xs.Pairwise (· < ·))
    (hd : ∀ x ∈ xs, x ∈ m.divisors)
    (hi : ∀ x ∈ xs, ∀ y ∈ m.divisors, y ≤ x → y ∈ xs) :
    xs.sum ≠ 2 ∧ xs.sum ≠ 5 := by
  cases xs with
  | nil => decide
  | cons x xs =>
    have hpos := Nat.pos_of_mem_divisors (hd x (by simp))
    have h1 := hi x (by simp) 1 (Nat.one_mem_divisors.mpr hm.ne') hpos
    obtain ⟨hx, hxs⟩ := List.pairwise_cons.mp hs
    have he : x = 1 := by
      rcases List.mem_cons.mp h1 with h | h
      · exact h.symm
      · have := hx 1 h
        omega
    subst x
    cases xs with
    | nil => decide
    | cons y ys =>
      have hy : 1 < y := hx y (by simp)
      cases ys with
      | nil =>
        have h4 : y ≠ 4 := by
          rintro rfl
          have h4d := (Nat.mem_divisors.mp (hd 4 (by simp))).1
          have h2d := Nat.mem_divisors.mpr ⟨(by decide : 2 ∣ 4).trans h4d, hm.ne'⟩
          have := hi 4 (by simp) 2 h2d (by decide)
          simp at this
        simp only [List.sum_cons, List.sum_nil, add_zero]
        omega
      | cons z zs =>
        have hz : y < z := (List.pairwise_cons.mp hxs).1 z (by simp)
        simp only [List.sum_cons]
        omega

/-- The missing values 2 and 5 cannot occur for any positive integer. -/
theorem exclusions {m n : ℕ} (hm : 0 < m)
    (h : OMA.S_oeis_a167485.IsInitialDivisorSum m n) : n ≠ 2 ∧ n ≠ 5 := by
  obtain ⟨j, rfl⟩ := h
  let xs := m.divisors.sort (· ≤ ·)
  have hs : (xs.take j ++ xs.drop j).Pairwise (· < ·) := by
    rw [List.take_append_drop]
    exact m.divisors.sortedLT_sort.pairwise
  obtain ⟨hl, _, hab⟩ := List.pairwise_append.mp hs
  apply excluded_prefix_sums hm (xs.take j) hl
  · intro x hx
    apply (Finset.mem_sort (· ≤ ·)).mp
    change x ∈ xs
    rw [← List.take_append_drop j xs]
    exact List.mem_append_left _ hx
  · intro x hx y hy hyx
    have hym : y ∈ xs := (Finset.mem_sort (· ≤ ·)).mpr hy
    rw [← List.take_append_drop j xs] at hym
    exact (List.mem_append.mp hym).resolve_right (fun hh => (hyx.not_gt (hab x hx y hh)))

end A167485

namespace A167485
open Finset OMA.S_oeis_a167485

/-- Truncated subset-sum updates preserve the bits needed by the startup range. -/
private def reachBits : List ℕ → ℕ
  | [] => 1
  | p::ps =>
    let m := reachBits ps
    (m ||| (m <<< p)) % (2^700)

private lemma reachBits_sound (ps : List ℕ) (hd : ps.Nodup) {s : ℕ}
    (h : (reachBits ps).testBit s = true) : s ∈ ps.toFinset.subsetSum := by
  induction ps generalizing s with
  | nil =>
    have hs := Nat.testBit_one_eq_true_iff_self_eq_zero.mp h
    simp [hs]
  | cons p ps ih =>
    obtain ⟨hp,hd⟩ := List.nodup_cons.mp hd
    simp only [reachBits,Nat.testBit_mod_two_pow,Nat.testBit_or,Nat.testBit_shiftLeft,
      Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
    rw [List.toFinset_cons]
    rcases h.2 with h|⟨hle,h⟩
    · exact subsetSum_mono (subset_insert _ _) (ih hd h)
    · have hh := subset_sum_insert_add (p:=p) (by simpa using hp) (ih hd h)
      rwa [show p+(s-p)=s by omega] at hh

/-- The four modest prime bands are verified by trial primality and subset sums. -/
private def startupBases : List ℕ := [3,5,7,31]
private def windowList : ℕ → List ℕ
  | 3 => [3,5,7]
  | 5 => [5,7,11,13,17,19,23]
  | 7 => [7,11,13,17,19,23,29,31,37,41,43,47]
  | 31 => [31,37,41,43,47,53,59,61,67,71,73,79]
  | _ => []

private lemma window_valid : startupBases.all (fun b =>
    decide (2 ≤ b ∧ (windowList b).Nodup) &&
    (windowList b).all (fun p => decide (p.Prime ∧ b ≤ p ∧ p < b^2))) = true := by decide +kernel

private def bandMask (b : ℕ) := reachBits (windowList b) <<< 1
private def allMasks : List ℕ → ℕ
  | [] => 0
  | m::ms => m ||| allMasks ms

private lemma allMasks_sound (ms : List ℕ) {s : ℕ} (h : (allMasks ms).testBit s=true) :
    ∃ m ∈ ms, m.testBit s=true := by
  induction ms with
  | nil => simp [allMasks] at h
  | cons m ms ih =>
    simp only [allMasks,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · exact ⟨m,by simp,h⟩
    · obtain ⟨z,hz,hh⟩ := ih h
      exact ⟨z,by simp [hz],hh⟩

private def easyValues : List ℕ := [0,3,7,10,15,22,28]
private def easyMask (s : ℕ) := (1:ℕ) <<< s

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem startup_checked : (allMasks (startupBases.map bandMask ++ easyValues.map easyMask)
    ||| (1 <<< 2) ||| (1 <<< 5)) % (2^169) = 2^169-1 := by decide +kernel

theorem supported_initial {n : ℕ} (hn : 0 < n) (h : PrimeSupported n) :
    ∃ m : ℕ, 0 < m ∧ IsInitialDivisorSum m n := by
  obtain ⟨b,T,P,hb,hP,hs⟩ := h
  obtain ⟨S,hS,ht⟩ := mem_subsetSum_iff.mp hs
  obtain ⟨m,hm,hv⟩ := initial_of_prime_sum S hb (fun p hp => hP p (hS hp))
  exact ⟨m,hm,by rwa [show 1+∑ p ∈ S,p=n by omega] at hv⟩

private lemma extract_bit {n M : ℕ} (hn : n ≤ 168) (h2 : n ≠ 2) (h5 : n ≠ 5)
    (hc : (M ||| (1 <<< 2) ||| (1 <<< 5)) % (2^169) = 2^169-1) : M.testBit n=true := by
  have hb := congrArg (fun m : ℕ => m.testBit n) hc
  have skip (q : ℕ) (hq : n ≠ q) : ((1:ℕ) <<< q).testBit n = false := by
    apply Bool.eq_false_iff.mpr
    intro he
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at he
    obtain ⟨hh,h⟩ := he
    have := Nat.testBit_one_eq_true_iff_self_eq_zero.mp h
    omega
  simp only [Nat.testBit_mod_two_pow,Nat.testBit_two_pow_sub_one,Nat.testBit_or,
    show n < 169 by omega,decide_true,Bool.true_and,skip 2 h2,skip 5 h5,Bool.or_false] at hb
  exact hb

private lemma band_good {b n : ℕ} (hb : b ∈ startupBases) (hh : (bandMask b).testBit n=true) :
    ∃ m : ℕ, 0 < m ∧ IsInitialDivisorSum m n := by
  obtain ⟨hbv,hpv⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp window_valid b hb)
  obtain ⟨hb2,hnd⟩ := of_decide_eq_true hbv
  rw [bandMask,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hh
  obtain ⟨hpos,hre⟩ := hh
  apply supported_initial (by omega : 0 < n)
  refine ⟨b,b^2-1,(windowList b).toFinset,by
    have : 0 < b^2 := by positivity
    omega,?_,
    reachBits_sound _ hnd hre⟩
  intro q hq
  obtain ⟨hp,hl,hu⟩ := of_decide_eq_true (List.all_eq_true.mp hpv q (List.mem_toFinset.mp hq))
  exact ⟨hp,hl,by omega⟩

private lemma divisor_prefix_witness (m j : ℕ) (ds : List ℕ)
    (hd : m.divisors = ds.toFinset) (hnd : ds.Nodup) (hs : ds.Pairwise (· ≤ ·)) :
    IsInitialDivisorSum m ((ds.take j).sum) := by
  refine ⟨j,?_⟩
  rw [hd, (List.toFinset_sort (· ≤ ·) hnd).mpr hs]

private lemma easy_good {v n : ℕ} (hv : v ∈ easyValues) (hh : (easyMask v).testBit n=true) :
    ∃ m : ℕ, 0 < m ∧ IsInitialDivisorSum m n := by
  simp only [easyMask,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hh
  have := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hh.2
  obtain rfl : v=n := by omega
  simp only [easyValues,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨1,by decide,0,rfl⟩
  · exact ⟨2,by decide,divisor_prefix_witness 2 2 [1, 2] (by decide +kernel) (by decide) (by decide)⟩
  · exact ⟨4,by decide,divisor_prefix_witness 4 3 [1, 2, 4] (by decide +kernel) (by decide) (by decide)⟩
  · exact ⟨12,by decide,divisor_prefix_witness 12 4 [1, 2, 3, 4, 6, 12] (by decide +kernel) (by decide) (by decide)⟩
  · exact ⟨8,by decide,divisor_prefix_witness 8 4 [1, 2, 4, 8] (by decide +kernel) (by decide) (by decide)⟩
  · exact ⟨20,by decide,divisor_prefix_witness 20 5 [1, 2, 4, 5, 10, 20] (by decide +kernel) (by decide) (by decide)⟩
  · exact ⟨12,by decide,divisor_prefix_witness 12 6 [1, 2, 3, 4, 6, 12] (by decide +kernel) (by decide) (by decide)⟩

private theorem startup_small {n : ℕ} (hn : n ≤ 168) (h2 : n ≠ 2) (h5 : n ≠ 5) :
    ∃ m : ℕ, 0 < m ∧ IsInitialDivisorSum m n := by
  let ms := startupBases.map bandMask ++ easyValues.map easyMask
  have hb : (allMasks ms).testBit n=true := extract_bit (M:=allMasks ms) hn h2 h5 startup_checked
  obtain ⟨z,hz,hh⟩ := allMasks_sound (s:=n) ms hb
  have belong : z ∈ startupBases.map bandMask ∨ z ∈ easyValues.map easyMask := List.mem_append.mp hz
  rcases belong with hb|he
  · obtain ⟨b,hb,he⟩ : ∃ b ∈ startupBases, bandMask b=z := List.mem_map.mp hb
    apply band_good (n:=n) (b:=b) hb
    rw [he]
    exact hh
  · obtain ⟨v,hv,hz⟩ : ∃ v ∈ easyValues, easyMask v=z := List.mem_map.mp he
    apply easy_good (n:=n) (v:=v) hv
    rw [hz]
    exact hh

private lemma band31_interval (s : ℕ) (hl : 167 ≤ s) (hu : s ≤ 167+328) :
    s ∈ (windowList 31).toFinset.subsetSum := by
  have hc : (reachBits (windowList 31) >>> 167) % (2^329) = 2^329-1 := by decide +kernel
  have h := congrArg (fun k : ℕ => k.testBit (s-167)) hc
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one,Nat.testBit_shiftRight,
    show s-167<329 by omega,decide_true,Bool.true_and] at h
  rw [show 167+(s-167)=s by omega] at h
  exact reachBits_sound _ (by decide +kernel) h

/-- After the twelve primes from 31 through 79 give a run of 329 consecutive sums,
the primes through 373 extend it beyond the first large seed. -/
theorem startup {n : ℕ} (hn : n ≤ 11614) (h2 : n ≠ 2) (h5 : n ≠ 5) :
    ∃ m : ℕ, 0 < m ∧ IsInitialDivisorSum m n := by
  by_cases hs : n ≤ 168
  · exact startup_small hs h2 h5
  let P := (windowList 31).toFinset
  let Q := (Ioc 79 373).filter Nat.Prime
  have hP : (windowList 31).all (fun p => decide (p.Prime ∧ 31 ≤ p ∧ p ≤ 79)) = true := by decide
  have props {p : ℕ} (hp : p ∈ P) : p.Prime ∧ 31 ≤ p ∧ p ≤ 79 :=
    of_decide_eq_true (List.all_eq_true.mp hP p (List.mem_toFinset.mp hp))
  have hsum : (∑ p ∈ Q,p) = 11548 := by decide +kernel
  have hS := extend_primes P 79 373 167 328 (by decide) (by decide) (fun _ h => (props h).2.2)
    band31_interval (n-1) (by omega) (by change n-1 ≤ 167+328+∑ p ∈ Q,p;rw [hsum];omega)
  apply supported_initial (by omega : 0 < n)
  refine ⟨31,373,P ∪ Q,by decide,?_,hS⟩
  intro p hp
  rcases mem_union.mp hp with h|h
  · obtain ⟨hp,hl,hu⟩ := props h
    exact ⟨hp,hl,by omega⟩
  · obtain ⟨hmem,hp⟩ := mem_filter.mp h
    have h' := mem_Ioc.mp hmem
    exact ⟨hp,by omega,h'.2⟩

end A167485

namespace A167485
open OMA.S_oeis_a167485

/-- The four certified prime intervals join the startup range to the first
asymptotic interval. -/
theorem finite_initial_cover {n : ℕ} (hn : n ≤ 2^256+1) (h2 : n ≠ 2) (h5 : n ≠ 5) :
    ∃ m : ℕ, 0 < m ∧ IsInitialDivisorSum m n := by
  by_cases h : n ≤ 11614
  · exact startup h h2 h5
  · exact supported_initial (by omega : 0 < n) (finite_bridge_cover (by omega) hn)

end A167485

open A167485 in
theorem OMA.solution : type_of% @OMA.S_oeis_a167485.main := by
  intro n
  constructor
  · rintro ⟨m, hm, h⟩
    exact exclusions hm h
  · rintro ⟨h2, h5⟩
    by_cases hsmall : n ≤ 2^256+1
    · exact finite_initial_cover hsmall h2 h5
    · let R (x : ℕ) : Prop := ∃ b T : ℕ, ∃ P : Finset ℕ,
        T < b^2 ∧ (∀ p ∈ P, p.Prime ∧ b ≤ p ∧ p ≤ T) ∧ x ∈ P.subsetSum
      have hlarge : R (n-1) :=
        dyadic_cover (fun h hh s hlo hhi => dyadic_scale h s hh hlo hhi) (by omega)
      exact supported_initial (by omega : 0 < n) hlarge
