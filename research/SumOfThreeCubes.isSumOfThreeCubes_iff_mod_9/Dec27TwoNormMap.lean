import Dec27TwoNorm
import Dec27IDTwist

/-! Two pure cubic norms with independent radicands. -/

namespace ThreeCubesResearch.TwoNorm
open NormGrid ID.Twist

variable {n d p q r w : ℚ}

def first (d p q : ℚ) : Row := ⟨q-d*p,q-p,q-p⟩
def second (d p q r w : ℚ) : Row := ⟨q+2*d*p,-w,r⟩

theorem first_norm : N d (first d p q) = (1-d)^2*(q^3-d*p^3) := by
  unfold first N
  ring

theorem difference (hw : w ≠ 0) :
    n*(N (n*d) (second d p q r w)-N d (first d p q)) =
      d*w^3*equation n (1-d) (p/w) ((q+2*p)/w) (n*r/w) := by
  rw [first_norm]
  unfold second N equation
  field_simp
  ring

theorem compare (hn : n ≠ 0) (hd : d ≠ 0) (hw : w ≠ 0) :
    N d (first d p q) = N (n*d) (second d p q r w) ↔
    equation n (1-d) (p/w) ((q+2*p)/w) (n*r/w)=0 := by
  have he := difference (n:=n) (d:=d) (p:=p) (q:=q) (r:=r) hw
  rw [eq_comm, ← sub_eq_zero, ← mul_eq_zero_iff_left hn, he,
    mul_eq_zero_iff_left (mul_ne_zero hd (pow_ne_zero 3 hw))]


theorem unscale {k l t : ℚ} (hn : n ≠ 0) (hk : 1-k ≠ 0) :
    N (1-k) (first (1-k) p (l-2*p)) =
      N (n*(1-k)) (second (1-k) p (l-2*p) (t/n) 1) ↔
    equation n k p l t=0 := by
  rw [compare hn hk one_ne_zero]
  rw [sub_sub_cancel,sub_add_cancel,mul_div_cancel₀ _ hn,div_one,div_one,div_one]

variable {X Y : Row}

structure Shape (d p q r w : ℚ) (X Y : Row) : Prop where
  h1 : X.s=X.t
  h2 : X.r-X.s=(1-d)*p
  h3 : Y.r-X.r=3*d*p
  h4 : q=X.s+p
  h5 : r=Y.t
  h6 : w= -Y.s

theorem Shape.projections (h : Shape d p q r w X Y) :
    X=first d p q ∧ Y=second d p q r w := by
  obtain ⟨a,b,c,e,f,g⟩ := h
  constructor <;> apply Vec.ext <;> simp only [first,second] <;> linarith

def colprod (A : Row) := A.r*A.s*A.t

def triples (t : ℚ) (W : Array3) :=
  colprod W.r+t*colprod W.s+t^2*colprod W.t

def index (n d : ℚ) (W : Array3) :=
  3*(n*triples d (transpose W)-triples (n*d) W)

theorem index_eq (W : Array3) :
    (collapse d (n*d) (transpose W)).r - (collapse (n*d) d W).r =
    3*d*index n d W := by
  simp only [collapse,transpose,plus,cube,prod,mul,sc,index,triples,colprod]
  ring

theorem from_array {W : Array3} (hx : X=collapse (n*d) d W)
    (hy : Y=collapse d (n*d) (transpose W)) (hp : p=index n d W)
    (h1 : X.s=X.t) (h2 : X.r-X.s=(1-d)*p)
    (hn : n ≠ 0) (hd : d ≠ 0) (hw : -Y.s ≠ 0) :
    equation n (1-d) (p/(-Y.s)) ((X.s+p+2*p)/(-Y.s)) (n*Y.t/(-Y.s))=0 := by
  have h3 : Y.r-X.r=3*d*p := by rw [hx,hy,hp,index_eq]
  have h : Shape d p (X.s+p) Y.t (-Y.s) X Y := ⟨h1,h2,h3,rfl,rfl,rfl⟩
  apply (compare hn hd hw).mp
  rw [← h.projections.1,← h.projections.2,hx,hy,symmetry]

#print axioms unscale
#print axioms from_array

end ThreeCubesResearch.TwoNorm
