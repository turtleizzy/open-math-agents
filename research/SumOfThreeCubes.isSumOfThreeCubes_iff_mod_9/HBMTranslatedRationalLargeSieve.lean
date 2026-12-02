import HBMTranslatedFareyGrid
import HBMTranslatedGridPerturbation

/-! Three-dimensional large sieve for reduced rational vectors, with the
cell bound and its analytic constant explicit. This is the spacing estimate
in Heath-Brown (2001), Lemma 13.1, used in the HBM Type II argument. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedRationalLargeSieve
open Finset HBMTranslatedFareyGrid HBMTranslatedFareyCluster HBMTranslatedGridAbel
  HBMTranslatedGridParseval ZMod AddChar

theorem bin_lt {S r a : ℕ} (sp : 0<S) (rp : 0<r) (ha : a<r) :
    bin S r a<S := (Nat.div_lt_iff_lt_mul rp).2 (Nat.mul_lt_mul_of_pos_left ha sp)

theorem bin_remainder {S r : ℕ} (sp : 0<S) (rp : 0<r) (a : ℕ) :
    let δ := (a:ℝ)/r-(bin S r a : ℝ)/S
    0≤δ ∧ δ≤1/S := by
  have sr : (0:ℝ)<S := by exact_mod_cast sp
  have rr : (0:ℝ)<r := by exact_mod_cast rp
  let u := S*a%r
  have eqr : (S:ℝ)*a=u+(r:ℝ)*bin S r a := by exact_mod_cast (Nat.mod_add_div (S*a) r).symm
  have e : (a:ℝ)/r-(bin S r a : ℝ)/S = (u:ℝ)/(r*S) := by
    field_simp [sr.ne',rr.ne']
    linarith only [eqr]
  dsimp only
  rw [e]
  refine ⟨by positivity,(div_le_iff₀ (mul_pos rr sr)).2 ?_⟩
  rw [show (1:ℝ)/S*(r*S)=r by field_simp]
  exact_mod_cast (Nat.mod_lt (S*a) rp).le

theorem e_grid {S : ℕ} [NeZero S] (b : ℕ) (x : ZMod S) :
    e ((b:ℝ)/S)^x.val=stdAddChar ((b:ZMod S)*x) := by
  have eg : e ((b:ℝ)/S)=stdAddChar (b:ZMod S) := by
    have eq := stdAddChar_coe (N:=S) (b:ℤ)
    rw [Int.cast_natCast] at eq
    rw [eq,e]
    congr 1
    push_cast
    ring
  rw [eg,← map_nsmul_eq_pow,nsmul_eq_mul,natCast_zmod_val,mul_comm]

def phase {S : ℕ} (w : Row) (x : Grid S 3) : ℂ :=
  ∏ i,e ((w.2 i:ℝ)/w.1)^(x i).val

def multiplicity (S Q : ℕ) : ℕ := 1+18*(4*Q^2/S)*(2*(4*Q^2/S)/Q+1)^2

theorem large_sieve {S Q : ℕ} [NeZero S] (qp : 0<Q) (W : Finset Row)
    (wd : ∀ w∈W,Q≤w.1 ∧ w.1≤2*Q) (wr : ∀ w∈W,Reduced w)
    (wn : ∀ w∈W,∀ i,w.2 i<w.1) (a : Grid S 3 → ℂ) :
    (∑ t : W,‖∑ x,a x*phase t.val x‖^2) ≤
      (multiplicity S Q:ℝ)*((1+2*Real.pi)^3)^2*(S:ℝ)^3*∑ x,‖a x‖^2 := by
  classical
  have sp := NeZero.pos S
  let b (t : W) (i : Fin 3) := tag S t.val i
  let g (t : W) : Grid S 3 := fun i => (b t i:ZMod S)
  have pos (t : W) := qp.trans_le (wd t.val t.property).1
  have small (t : W) (i) : b t i<S := bin_lt sp (pos t) (wn t.val t.property i)
  have val (t : W) (i) : (g t i).val=b t i := ZMod.val_natCast_of_lt (small t i)
  have cells (v) : (univ.filter fun t => g t=v).card ≤ multiplicity S Q := by
    apply (card_le_card_of_injOn (t:=W.filter (fun w => tag S w=fun i => (v i).val))
      (fun t : W => t.val) _ Subtype.val_injective.injOn).trans (bin_card sp qp W wd wr _)
    intro t ht
    apply mem_filter.2 ⟨t.property,?_⟩
    funext i
    have eq := congrFun (mem_filter.1 ht).2 i
    exact (val t i).symm.trans (congrArg ZMod.val eq)
  let δ (t : W) (i : Fin 3) := (t.val.2 i:ℝ)/t.val.1-(b t i:ℝ)/S
  have hr (t : W) (i) : 0≤δ t i ∧ δ t i≤1/S := bin_remainder sp (pos t) _
  have ep (t : W) (x : Grid S 3) : phase t.val x=base (g t) x*∏ i,e (δ t i)^(x i).val := by
    rw [phase,base,←prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    rw [←e_grid (b t i) (x i),←mul_pow,←e_add]
    dsimp only [δ]
    congr 2
    ring
  simp_rw [ep]
  exact HBMTranslatedGridPerturbation.perturbed g _ cells _ (fun _ _ => e_unit _)
    (fun t i => e_small (hr t i).1 (hr t i).2) a
theorem multiplicity_shape {S Q : ℕ} (qp : 0<Q) :
    multiplicity S Q*S^3 ≤ S^3+144*Q^2*S^2+9216*Q^4 := by
  let t := 4*Q^2/S
  let k := 2*t/Q
  have ht : t*S≤4*Q^2 := Nat.div_mul_le_self ..
  have hk : k*Q≤2*t := Nat.div_mul_le_self ..
  have hk' : k*S≤8*Q := by
    apply Nat.le_of_mul_le_mul_right (c:=Q) _ qp
    calc
      k*S*Q = k*Q*S := by ring
      _ ≤ (2*t)*S := Nat.mul_le_mul_right S hk
      _ = 2*(t*S) := by ring
      _ ≤ 2*(4*Q^2) := Nat.mul_le_mul_left 2 ht
      _ = 8*Q*Q := by ring
  have hlin : (k+1)*S≤8*Q+S := by simpa [Nat.add_mul] using Nat.add_le_add_right hk' S
  have hs : (8*Q+S)^2≤2*(8*Q)^2+2*S^2 := by
    zify
    nlinarith [sq_nonneg ((8:ℤ)*Q-S)]
  calc
    _ = S^3+18*(t*S)*((k+1)*S)^2 := by unfold multiplicity; change (1+18*t*(k+1)^2)*S^3=_; ring
    _ ≤ S^3+18*(4*Q^2)*(2*(8*Q)^2+2*S^2) := by
      gcongr
      exact (Nat.pow_le_pow_left hlin 2).trans hs
    _ = _ := by ring

theorem large_sieve_shape {S Q : ℕ} [NeZero S] (qp : 0<Q) (W : Finset Row)
    (wd : ∀ w∈W,Q≤w.1 ∧ w.1≤2*Q) (wr : ∀ w∈W,Reduced w)
    (wn : ∀ w∈W,∀ i,w.2 i<w.1) (a : Grid S 3 → ℂ) :
    (∑ t : W,‖∑ x,a x*phase t.val x‖^2) ≤
      (1+2*Real.pi)^6*((S:ℝ)^3+144*Q^2*S^2+9216*Q^4)*∑ x,‖a x‖^2 := by
  apply (large_sieve qp W wd wr wn a).trans
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => sq_nonneg _)
  calc
    _ = (1+2*Real.pi)^6 * ((multiplicity S Q:ℝ)*(S:ℝ)^3) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast multiplicity_shape (S:=S) qp) (by positivity)

#print axioms large_sieve
#print axioms large_sieve_shape
end ThreeCubesResearch.HBMTranslatedRationalLargeSieve
