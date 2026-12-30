import Dec30SieveCycle

/-! The mean of independent local factors is the product of their means. -/
namespace ThreeCubesResearch.Sieve

noncomputable section
open Finset Filter
set_option maxHeartbeats 1200000

variable {p m n i j d q R : ℕ} {f g : Plane}

theorem reduce [NeZero m] [NeZero n] (h : m.Coprime n) (x : ZMod (m*n)) :
    x.val ≡ (ZMod.chineseRemainder h x).1.val [MOD m] ∧
    x.val ≡ (ZMod.chineseRemainder h x).2.val [MOD n] := by
  have e : ((x.val:ZMod m),(x.val:ZMod n)) = ZMod.chineseRemainder h x := by
    conv_rhs => rw [←ZMod.natCast_zmod_val x,map_natCast]
    rfl
  rw [← ZMod.natCast_eq_natCast_iff,← ZMod.natCast_eq_natCast_iff,
    ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
  exact ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩

theorem factor_box [NeZero m] [NeZero n] (h : m.Coprime n) (u : Cycle m f) (v : Cycle n g) :
    box (m*n) (m*n) (f*g) = box m m f * box n n g := by
  let r := (ZMod.chineseRemainder h).toEquiv
  let E := (Equiv.prodCongr r r).trans (Equiv.prodProdProdComm _ _ _ _)
  rw [← val_box,←val_box m,←val_box n]
  have pair_sum :
      (∑ z : (ZMod m × ZMod m) × ZMod n × ZMod n,
        f (z.1.1.val,z.1.2.val)*g (z.2.1.val,z.2.2.val)) =
       (∑ x : ZMod m × ZMod m, f (x.1.val,x.2.val)) *
       (∑ y : ZMod n × ZMod n, g (y.1.val,y.2.val)) := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_comm
  rw [←pair_sum]
  refine Fintype.sum_equiv E _ _ ?_
  rintro ⟨x,y⟩
  rw [Pi.mul_apply]
  exact congrArg₂ (· * ·) (u _ _ _ _ (reduce h x).1 (reduce h y).1)
    (v _ _ _ _ (reduce h x).2 (reduce h y).2)

theorem factor_mean (hm : 0< m) (hn : 0< n)
    (h : m.Coprime n) (u : Cycle m f) (v : Cycle n g) :
    mean (m*n) (f*g) = mean m f * mean n g := by
  let : NeZero m := ⟨hm.ne'⟩
  let : NeZero n := ⟨hn.ne'⟩
  rw [mean,mean,mean,factor_box h u v,Nat.cast_mul,mul_pow,div_mul_div_comm]

theorem mean_prod {T : Finset ℕ} {F : ℕ → Plane}
    (pr : ∀ p ∈ T, Nat.Prime p) (h : ∀ p ∈ T, Cycle p (F p)) :
    mean (∏ p ∈ T, p) (∏ p ∈ T, F p) = ∏ p ∈ T, mean p (F p) := by
  induction T using Finset.induction_on with
  | empty => simpa using mean_one (by decide : 0<1)
  | @insert p T hp ih =>
    have prime := pr p (mem_insert_self _ _)
    have a := fun x hx => pr x (Finset.mem_insert_of_mem hx)
    have b := fun x hx => h x (Finset.mem_insert_of_mem hx)
    have c : p.Coprime (∏ q ∈ T, q) := by
      apply Nat.Coprime.prod_right
      intro q hq
      exact (Nat.coprime_primes prime (a q hq)).mpr (by rintro rfl; contradiction)
    rw [prod_insert hp,prod_insert hp,prod_insert hp,
      factor_mean prime.pos (prod_pos fun x hx => (a x hx).pos) c
        (h _ (mem_insert_self _ _)) (Cycle.prod b),ih a b]

#print axioms factor_mean
#print axioms mean_prod

end

end ThreeCubesResearch.Sieve
