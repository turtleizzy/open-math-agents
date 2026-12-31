import Dec31ACFit
import Dec31ACSolve

/-! The second batch gives one test at the chosen prime power. -/
namespace ThreeCubesResearch.AC

set_option maxHeartbeats 850000
noncomputable section

open Stride XS FR MeshSharp

variable {m k l s : ℕ} {n a b c d t u v x y z R D H : ℤ} {i j : Fin 3}
  {A B C X Y Z V W N : Vec}
  {P Q : Vec → ℤ → Prop}

open FX.Mesh
variable {p q r h b₀ : ℕ} {U : Vec}

open Finset
open scoped Classical

variable {I : Finset ℕ} {L : ℕ}
  {T F : ℕ → Vec} {a₀ : ℕ → ℤ}

structure Later (R n : ℤ) (s : ℕ) (X : Vec) (q : ℕ) (Z Y : Vec) : Prop
    extends Bridge R n s X Y where
  lower : R^20000 < (q:ℤ)
  upper : (q:ℤ) ≤ R^25000
  fan : Fan n s X q Z
  link : ∀ i, (q:ℤ) ∣ Z i-Y i

theorem Note.tiny (f : Note s X q Z W a) (l : R^20000 < (q:ℤ)) :
    R^5000*sz W < (q:ℤ) := by
  have p : (0:ℤ) < q := lt_of_le_of_lt (by positivity) l
  have u := sz_nonneg W
  apply (pow_lt_pow_iff_left₀ (by positivity) p.le (by decide : 4 ≠ (0:ℕ))).mp
  rw [mul_pow,←pow_mul,show (5000:ℕ)*4=20000 from rfl]
  exact (mul_le_mul_of_nonneg_left f.size (by positivity : 0 ≤ R^20000)).trans_lt
    ((mul_lt_mul_of_pos_right l (pow_pos p 3)).trans_eq (by rw [pow_succ' (q:ℤ) 3]))

theorem Later.test (g : Later R n s X q Z Y) (f : Squarefree s)
    (r : 16 ≤ R) (e : Cost R 1 n) (hn : n ≠ 0) : ∃ W a, Test R n s X q Y W a := by
  have h : 2 ≤ R := by omega
  have h8 : Cost R 1 8 := FR.single (by norm_num;omega)
  have h₀ : Cost R 1 |n| := by simpa [Cost] using e
  have l : (8*|n|)^4 ≤ (q:ℤ) := le_trans (le_abs_self _) (le_trans
    (((h8.mul h₀).pow 4).raise h (by decide : (1+1)*4 ≤ 20000)) g.lower.le)
  obtain ⟨W,a,w⟩ := g.fan.note hn l f
  have t : (q:ℤ) ∣ cube Y-n := by
    have b := dvd_sub g.fan.base.legal (cube_congr g.link)
    simpa only [sub_sub_sub_cancel_left] using b
  refine ⟨W,a,g.toBridge,t,w.nz,parallel_change w.dir g.link,w.tiny g.lower,
    fun i => ?_,?_,w.read,?_⟩
  · have v : Cost R 25000 (W i) := le_trans ((coord _ i).trans w.le) g.upper
    exact v.raise h (by decide)
  · apply w.charge.trans
    rw [show (50000:ℕ)=25000*2 from rfl,pow_mul]
    exact pow_le_pow_left₀ (by positivity) g.upper 2
  rw [←w.exact,commute W Y,commute W Z]
  exact dvd_sub_comm.mp (dot_change g.link W)

#print axioms Later.test

end
end ThreeCubesResearch.AC
