import Dec30QCLineDigit
import Dec30QCLineSpin

/-! Two convenient orientations for the six small exceptional primes. -/
namespace ThreeCubesResearch.QC

namespace Line

variable {A : Type*} [CommRing A]

def r0 (u : Bool) : A := if u then -1 else 1
def s0 (u : Bool) : A := if u then -1 else 0

theorem initial_r (u : Bool) : real u (1:A) 0=r0 u := by
  cases u <;> simp [r0,real,re,im]

theorem initial_s (u : Bool) : imag u (1:A) 0=s0 u := by
  cases u <;> simp [s0,imag,re,im]

def sx (u : Bool) (m t : A) := if u then t else t-3*m^2*(2+3*m*t)
def sy (u : Bool) (m t : A) := if u then 3*m*t+3*m^3*(3*m*t-1) else 1+3*m^3*(2+3*m*t)
def sz (u : Bool) (m t : A) := if u then -1-3*m^3*(3*m*t-1) else 1+3*m*t-3*m^3*(2+3*m*t)

theorem sample (u : Bool) (m t : A) :
    (r0 u-s0 u-3*m^3)*sy u m t+(s0 u-3*m^3)*sz u m t=1 ∧
    -(r0 u+3*m^3)*sy u m t+(r0 u-s0 u-3*m^3)*sz u m t=3*m*1*sx u m t := by
  cases u <;> simp only [r0,s0,sx,sy,sz,Bool.false_eq_true,if_true,if_false] <;> constructor <;> ring

def trial (u : Bool) (m t n r : A) : Prop :=
  sx u m t ^3+sy u m t ^3+sz u m t ^3=n ∧
  r*slope m 1 (r0 u) (s0 u) (sx u m t) (sy u m t) (sz u m t)≠0

instance [DecidableEq A] (u : Bool) (m t n r : A) : Decidable (trial u m t n r) := by
  unfold trial
  infer_instance

def fits (u : Bool) (i : ℕ) : Prop :=
  if u then i%9=0 ∨ i%9=7 else i%9=1 ∨ i%9=3

instance (u : Bool) (i : ℕ) : Decidable (fits u i) := by
  unfold fits
  split <;> infer_instance

def table (q r : ℕ) (u : Bool) (l : List ℕ) : Prop :=
  ∀ i : Fin q, (q=27 → fits u i.val) →
    trial u ((l.getD i.val 0%10 : ℕ) : ZMod q) ((l.getD i.val 0/10 : ℕ) : ZMod q) i.val r

instance (q r : ℕ) (u : Bool) (l : List ℕ) : Decidable (table q r u l) := by
  unfold table
  infer_instance

def hasSample (q r : ℕ) (u : Bool) := ∀ n : ZMod q, (q=27 → fits u n.val) →
    ∃ m t : ZMod q, trial u m t n r

theorem table_good {q r : ℕ} [NeZero q] {u : Bool} {l : List ℕ} (h : table q r u l) :
    hasSample q r u := by
  intro n hn
  have e := h ⟨n.val,n.val_lt⟩ hn
  simp only [ZMod.natCast_zmod_val] at e
  exact ⟨_,_,e⟩

theorem sample2 : hasSample 8 2 false :=
  table_good (l := [21,70,1,10,61,30,41,50]) (by decide)

#print axioms sample
#print axioms sample2

end Line

end ThreeCubesResearch.QC
