import Dec29SevenResonance
import Dec30SCritLattice
import Dec29StrideLinear

/-! Short nonzero directions and a fixed improvement in the product of the two heights. -/
namespace ThreeCubesResearch.LG

open Stride FX.Mesh DyadicCount
open scoped Classical
set_option maxHeartbeats 900000

noncomputable section

variable {n C K r : ℤ} {b q d t m s j k h Y L : ℕ}
  {U V W X Z : Vec} {T : ℕ → Vec}


def On (T : ℕ → Vec) (q : ℕ) (V : Vec) :=
  V ≠ 0 ∧ Seven.parallel q V (T q)

structure Least (T : ℕ → Vec) (q : ℕ) (V : Vec) : Prop where
  onLine : On T q V
  small : ∀ W, On T q W → sz V ≤ sz W

def Gain (T : ℕ → Vec) (q : ℕ) :=
  ∃ V, On T q V ∧ 72*sz V*sz (T q) < (q:ℤ)^2

def Alone (T : ℕ → Vec) (b : ℕ) (V : Vec) (L : ℕ) :=
  ∀ W, On T b W → sz W ≤ (L:ℤ)*sz V → cross V W=0

theorem On.down (a : On T q V) (w : Row n T) (e : b ∣ q) (p : 0 < q) :
    On T b V := by
  obtain ⟨z,c,u⟩ := a
  have f := w.compatible _ _ (Nat.pos_of_dvd_of_pos e p) p e
  refine ⟨z,c,fun i => ?_⟩
  rw [show V i-c*T b i^2 = V i-c*T q i^2+c*(T q i-T b i)*(T q i+T b i) by ring]
  exact dvd_add ((Int.natCast_dvd_natCast.mpr e).trans (u i))
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (f i) _) _)

theorem On.up (a : On T b V) (w : Row n T) (p : 0 < b) (e : 0 < t) :
    On T (b*t) ((t:ℤ) • V) := by
  obtain ⟨z,c,u⟩ := a
  have f := w.compatible b (b*t) p (by positivity) (dvd_mul_right _ _)
  refine ⟨smul_ne_zero (by positivity) z,(t:ℤ)*c,fun i => ?_⟩
  rw [Nat.cast_mul,Pi.smul_apply,smul_eq_mul,show (t:ℤ)*V i-t*c*T (b*t) i^2 =
    (V i-c*T b i^2-c*(T (b*t) i-T b i)*(T (b*t) i+T b i))*t by ring]
  exact mul_dvd_mul_right (dvd_sub (u i)
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (f i) _) _)) _

theorem On.least (a : On T q V) : ∃ W, Least T q W := by
  have l : ∃ u : ℕ, ∃ W, On T q W ∧ sz W=(u:ℤ) :=
    ⟨(sz V).natAbs,V,a,(Int.natAbs_of_nonneg (sz_nonneg _)).symm⟩
  obtain ⟨W,e,g⟩ := Nat.find_spec l
  refine ⟨W,e,fun Z h => ?_⟩
  rw [g,←Int.natAbs_of_nonneg (sz_nonneg Z)]
  exact_mod_cast Nat.find_min' l
    (show ∃ R, On T q R ∧ sz R=((sz Z).natAbs:ℤ) from
      ⟨Z,h,(Int.natAbs_of_nonneg (sz_nonneg _)).symm⟩)

theorem Least.gain (a : Least T q V) (w : Gain T q) :
    72*sz V*sz (T q) < (q:ℤ)^2 := by
  obtain ⟨U,l,z⟩ := w
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (a.small _ l) (by decide)) (sz_nonneg _)) z

#print axioms On.up
#print axioms On.least

end
end ThreeCubesResearch.LG
