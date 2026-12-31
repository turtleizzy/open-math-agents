import Dec31ACTouch
import Dec30SCritPigeon

/-! The Dirichlet box with gradient content controlled by the level, including primes dividing it. -/
namespace ThreeCubesResearch.AC

set_option maxHeartbeats 850000
noncomputable section

open Stride XS FR MeshSharp

variable {m k l s : ℕ} {n a b c d t u v x y z R D H : ℤ} {i j : Fin 3}
  {A B C X Y Z V W N : Vec}
  {P Q : Vec → ℤ → Prop}

open FX.Mesh
variable {p q r h b₀ : ℕ} {U : Vec}

open SCrit

theorem range_count (q N : ℕ) (z : 0 < q) (h : 0 < N) :
    ∃ t, q ≤ t*N ∧ ∀ a : Fin t, a.val*N < q := by
  refine ⟨(q-1)/N+1,?_,fun a => ?_⟩
  · rw [add_mul,one_mul,mul_comm ((q-1)/N)]
    have := Nat.mod_add_div (q-1) N
    have := Nat.mod_lt (q-1) h
    omega
  exact (Nat.mul_le_mul_right N (Nat.le_of_lt_succ a.isLt)).trans_lt
    ((Nat.div_mul_le_self _ _).trans_lt (by omega))

theorem contraction (g : (q:ℤ) ∣ cube X-n)
    (f : ∀ i, (q:ℤ) ∣ a*X i^2) : (q:ℤ) ∣ a*n := by
  have t := dvd_add (dvd_add (dvd_mul_of_dvd_left (f 0) (X 0))
    (dvd_mul_of_dvd_left (f 1) (X 1))) (dvd_mul_of_dvd_left (f 2) (X 2))
  convert dvd_sub t (dvd_mul_of_dvd_right g a) using 1 <;> try rfl
  unfold cube
  ring

theorem box (z : 0 < q) (hn : n ≠ 0) (e : (q:ℤ) ∣ cube X-n) :
    ∃ V, V ≠ 0 ∧ Seven.parallel q V X ∧ sz V^3 ≤ 8*(|n| *(q:ℤ)^2) := by
  have hq : (0:ℤ) < q := by exact_mod_cast z
  have ha := abs_pos.mpr hn
  obtain ⟨t,lo₀,hi₀⟩ := range_count q n.natAbs z (Int.natAbs_pos.mpr hn)
  have l : (q:ℤ) ≤ t*|n| := by simpa using Int.ofNat_le.mpr lo₀
  have p : (0:ℤ) < t := by
    exact_mod_cast (Nat.pos_of_mul_pos_right (z.trans_le lo₀))
  obtain ⟨H,hH,lo,hi⟩ := cube_root (|n| *(q:ℤ)^2) (by positivity)
  let tag : Box H × Fin t → Fin 3 → Fin q := fun x j =>
    (stamp hq (point x.1 j - (x.2.val:ℤ) * X j^2)).cast (Int.toNat_natCast q)
  have coll : ¬Function.Injective tag := by
    intro inj
    have k := Int.ofNat_le.mpr (Fintype.card_le_of_injective tag inj)
    simp only [Box,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
      Nat.cast_mul,Nat.cast_pow,Int.toNat_of_nonneg (by omega : 0 ≤ H+1)] at k
    have v := lo.trans_lt (pow_lt_pow_left₀ (by omega : H < H+1)
      (by omega) (by decide : (3:ℕ) ≠ 0))
    linarith only [k,mul_le_mul_of_nonneg_right l (sq_nonneg (q:ℤ)),mul_lt_mul_of_pos_right v p]
  unfold Function.Injective at coll
  push Not at coll
  obtain ⟨⟨x,a⟩,⟨y,b⟩,eq,ne⟩ := coll
  have hit (i) : (q:ℤ) ∣ point x i - point y i - ((a.val:ℤ)-b.val)*X i^2 := by
    rw [show point x i - point y i - ((a.val:ℤ)-b.val)*X i^2 =
         (point x i-a.val*X i^2)-(point y i-b.val*X i^2) by ring]
    exact stamp_dvd hq (Fin.ext (congrArg Fin.val (congrFun eq i)))
  refine ⟨point x - point y,?_,⟨_,hit⟩,
    (pow_le_pow_left₀ (sz_nonneg _) (box_small _ _) 3).trans hi⟩
  intro f
  have hy := point_injective (sub_eq_zero.mp f)
  subst y
  have d := contraction (a:=(a.val:ℤ)-b.val) e (fun i => by simpa using hit i)
  have small (a : Fin t) : (a.val:ℤ)*|n| < q := by simpa using Int.ofNat_lt.mpr (hi₀ a)
  have eq₀ := zero_of_small_dvd d (by
    rw [abs_mul,abs_sub_comm]
    rcases le_total (a.val:ℤ) b.val with ab|ab
    · rw [abs_of_nonneg (sub_nonneg.mpr ab),sub_mul]
      linarith only [small b,mul_nonneg (Int.natCast_nonneg a.val) ha.le]
    rw [abs_of_nonpos (sub_nonpos.mpr ab),neg_mul,sub_mul]
    linarith only [small a,mul_nonneg (Int.natCast_nonneg b.val) ha.le])
  have hab : a=b := Fin.ext (by exact_mod_cast sub_eq_zero.mp ((mul_eq_zero.mp eq₀).resolve_right hn))
  exact ne (by rw [hab])

#print axioms box

end
end ThreeCubesResearch.AC
