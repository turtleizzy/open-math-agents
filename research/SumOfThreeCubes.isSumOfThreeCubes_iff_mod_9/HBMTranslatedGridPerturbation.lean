import HBMTranslatedLargeSieveTransfer
import HBMTranslatedGridAbel
import HBMTranslatedGridParseval

/-! Log-free multidimensional large sieve for points lying within 1/S of
grid frequencies. The proof is finite and uses a variation weight in each
coordinate, Plancherel, and cell multiplicity. -/
noncomputable section
namespace ThreeCubesResearch.HBMTranslatedGridPerturbation
open Finset HBMTranslatedGridAbel HBMTranslatedGridParseval

theorem perturbed {S m : ℕ} [NeZero S] {Ω : Type*} [Fintype Ω]
    (tag : Ω→Grid S m) (M : ℕ) (hm : ∀ g,(univ.filter fun t => tag t=g).card≤M)
    (d : Ω→Fin m→ℂ) (du : ∀ t i,‖d t i‖=1) (ds : ∀ t i,‖d t i-1‖≤2*Real.pi/S)
    (a : Grid S m→ℂ) :
    (∑ t,‖∑ x,a x*(base (tag t) x * ∏ i,d t i^(x i).val)‖^2) ≤
      (M:ℝ)*((1+2*Real.pi)^m)^2*(S:ℝ)^m*∑ x,‖a x‖^2 := by
  classical
  let K := Fin m → Cut S
  let cut (k : K) (x : Grid S m) := ∏ i,mask (k i) (x i).val
  let co (t : Ω) (k : K) := ∏ i,coeff (d t i) (k i)
  let w (k : K) := ∏ i,weight (k i)
  have hc (k : K) (x) : ‖cut k x‖≤1 := by
    dsimp only [cut]
    rw [norm_prod]
    exact prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => mask_norm ..)
  have wp (k : K) : 0≤w k := prod_nonneg (fun _ _ => weight_nonneg _)
  have cw (t : Ω) (k : K) : ‖co t k‖≤w k := by
    dsimp only [co]
    rw [norm_prod]
    exact prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => coeff_norm _ (du t i) (ds t i) _)
  have sw : (∑ k,w k)=(1+2*Real.pi)^m := by
    dsimp only [w]
    rw [←Fintype.prod_sum (fun (_ : Fin m) (k : Cut S) => weight k)]
    simp [weight_sum (NeZero.pos S)]
  rw [←sw]
  apply HBMTranslatedLargeSieveTransfer.transfer tag M hm base _ (by positivity)
    (fun b => (parseval b).le) cut hc co w cw wp
  intro t x
  congr 1
  dsimp only [cut,co]
  simp_rw [←prod_mul_distrib]
  rw [←Fintype.prod_sum (fun i k => coeff (d t i) k*mask k (x i).val)]
  exact prod_congr rfl fun i _ => (expansion _ _ (x i).val_lt.le).symm
#print axioms perturbed
end ThreeCubesResearch.HBMTranslatedGridPerturbation
