import Std
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace A277056
abbrev Dig := List Nat
def V (b : Nat) : Dig → Nat
  | [] => 0
  | x :: xs => x * b ^ xs.length + V b xs
def OK (b : Nat) (xs : Dig) := ∀ x ∈ xs, x < b
def AllD (b : Nat) (xs : Dig) := ∀ x < b, x ∈ xs
def Pan (b n : Nat) := ∃ x xs, 0 < x ∧ OK b (x :: xs) ∧ V b (x :: xs) = n ∧ AllD b (x :: xs)
def R (b n : Nat) := V b (List.replicate n 1)
def Works (b k : Nat) := ∃ N, ∀ L ≥ N, Pan b (k * R b L)
def Q (m : Nat) : Dig := 1 :: 0 :: List.range' 2 (m-2)
variable {b m n r x y : Nat} {s t : Dig}
@[simp] theorem okC : OK b (x::s) ↔ x < b ∧ OK b s := by simp [OK]
@[simp] theorem okA : OK b (s++t) ↔ OK b s ∧ OK b t := by
  simp [OK]; grind
theorem small (_hb : 1 < b) (h : OK b s) : V b s < b^s.length := by
  induction s with
  | nil => simp [V]
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := okC.mp h
    have := Nat.mul_le_mul_right (b^l.length) ha
    rw [List.length_cons, Nat.pow_succ, Nat.mul_comm, V]
    rw [Nat.succ_mul] at this
    specialize ih hl
    omega
theorem headle (hb : 1 < b) (len : s.length = t.length) (h : OK b t)
    (e : V b (x::s) ≤ V b (y::t)) : x ≤ y := by
  rw [V,V,len] at e
  have := small hb h
  apply Nat.le_of_not_gt; intro hh
  have z := Nat.mul_le_mul_right (b^t.length) hh
  rw [Nat.succ_mul] at z
  omega
theorem uniq (hb : 1 < b) (len : s.length = t.length) (h : OK b s) (g : OK b t)
    (e : V b s = V b t) : s = t := by
  induction s generalizing t with
  | nil => simpa using len.symm
  | cons a l ih =>
    cases t with
    | nil => simp at len
    | cons c u =>
      simp at len h g
      have eq := Nat.le_antisymm (headle hb len g.2 (Nat.le_of_eq e)) (headle hb len.symm h.2 (Nat.le_of_eq e.symm))
      subst c
      rw [V,V,len] at e
      rw [ih len h.2 g.2 (by omega)]
theorem padded (hb : 1 < b) (h : OK b s) (p : Pan b (V b s)) : AllD b s := by
  obtain ⟨a,l,ha,hl,e,f⟩ := p
  have z := small hb h
  have u : b^l.length ≤ V b (a::l) := by
    have := Nat.mul_le_mul_right (b^l.length) ha
    rw [Nat.one_mul] at this
    rw [V]; omega
  have ll : l.length < s.length := by
    apply Nat.lt_of_not_ge; intro w
    have := Nat.pow_le_pow_right (by omega : b > 0) w
    omega
  let k := s.length - (a::l).length
  have aux (i : Nat) : V b (List.replicate i 0 ++ (a::l)) = V b s := by
    induction i with
    | zero => simpa
    | succ i ih => simpa [List.replicate_succ,V] using ih
  have eq := uniq hb (s := List.replicate k 0 ++ (a::l)) (t := s)
    (by simp [k]; omega) (okA.mpr ⟨by simp [OK,List.mem_replicate]; omega,hl⟩) h (aux k)
  rw [← eq]
  exact fun i hi => List.mem_append.mpr (.inr (f i hi))
theorem reprN (hb : 1 < b) (hn : n < b^m) : ∃ l : Dig, l.length = m ∧ OK b l ∧ V b l = n := by
  induction m generalizing n with
  | zero => simp at hn; exact ⟨[],rfl,by simp [OK],by simp [V]; omega⟩
  | succ m ih =>
    have pos := Nat.pow_pos (by omega : 0 < b) (n:=m)
    obtain ⟨l,le,o,e⟩ := ih (Nat.mod_lt n pos)
    refine ⟨n / b^m :: l, by simp [le], okC.mpr ⟨(Nat.div_lt_iff_lt_mul pos).mpr ?_,o⟩, ?_⟩
    · simpa [Nat.pow_succ,Nat.mul_comm] using hn
    · rw [V,le,e,Nat.mul_comm,Nat.div_add_mod]
def S : Dig → Nat
 | [] => 0
 | a::l => a + S l
theorem SA (l u : Dig) : S (l++u) = S l + S u := by
  induction l <;> simp_all [S,Nat.add_assoc]
theorem SP (h : s.Perm t) : S s = S t := by
  induction h <;> simp_all [S] <;> omega
theorem permOf (h : s.Nodup) (f : ∀ i ∈ s, i ∈ t) (l : t.length ≤ s.length) : s.Perm t := by
  induction s generalizing t with
  | nil => simp at l; simp [l]
  | cons a u ih =>
    obtain ⟨v,w,rfl⟩ := List.mem_iff_append.mp (f a (by simp))
    simp at h l f
    apply List.Perm.trans _ List.perm_middle.symm
    apply List.Perm.cons
    apply ih h.2 _ (by simp; omega)
    intro i hi
    simp; specialize f
    grind
theorem count (h : AllD b s) (l : s.length ≤ b) :
    s.Nodup ∧ 2*S s + b = b*b := by
  have p := permOf (s:=List.range b) List.nodup_range
    (fun i hi => h i (List.mem_range.mp hi)) (by simpa)
  refine ⟨p.nodup List.nodup_range, ?_⟩
  rw [← SP p]
  clear p h l
  induction b with
  | zero => simp [S]
  | succ n ih => rw [List.range_succ,SA]; simp [S]; grind
theorem VA (b : Nat) (l u : Dig) : V b (l++u) = V b l * b^u.length + V b u := by
  induction l with
  | nil => simp [V]
  | cons a l ih => rw [List.cons_append,V,ih,List.length_append,Nat.pow_add,V]; grind
theorem RS (b n : Nat) : R b (n+1) = b^n + R b n := by
  simp [R,List.replicate_succ,V]
theorem geom (hb : 1 < b) (n : Nat) : (b-1)*R b n + 1 = b^n := by
  induction n with
  | zero => simp [R,V]
  | succ n ih =>
    rw [RS,Nat.pow_succ]
    have e : b-1+1=b := by omega
    have a := congrArg (fun z => z*b^n) e
    grind
theorem rep (b r n : Nat) : V b (List.replicate n r) = r*R b n := by
  induction n with
  | zero => simp [R,V]
  | succ n ih => rw [List.replicate_succ,V,List.length_replicate,ih,RS]; grind

inductive Sub (b r : Nat) : Dig → Dig → Nat → Prop
 | nil : Sub b r [] [] 0
 | step {l u : Dig} {a d c e : Nat} : Sub b r l u c → e ≤ 1 → d < b →
     a+d+c = r+b*e → Sub b r (a::l) (d::u) e
variable {c : Nat}
theorem info (h : Sub b r s t c) : c ≤ 1 ∧ OK b t ∧ t.length = s.length ∧
    V b s + V b t = r*R b s.length + c*b^s.length := by
  induction h with
  | nil => simp [OK,V,R]
  | @step l u a d i j h he hd eq ih =>
    obtain ⟨_,o,le,v⟩ := ih
    refine ⟨he,okC.mpr ⟨hd,o⟩,by simp [le],?_⟩
    rw [V,V,le,List.length_cons,RS,Nat.pow_succ]
    have z := congrArg (fun w => w*b^l.length) eq
    grind
theorem subEx (hr : 0 < r) (rb : r < b) (hs : OK b s) : ∃ t c, Sub b r s t c := by
  induction s with
  | nil => exact ⟨_,_,.nil⟩
  | cons a l ih =>
    obtain ⟨ha,o⟩ := okC.mp hs
    obtain ⟨u,i,h⟩ := ih o
    have := (info h).1
    by_cases w : a+i ≤ r
    · exact ⟨_,_,.step (d:=r-(a+i)) (e:=0) h (by decide) (by omega) (by simp; omega)⟩
    · exact ⟨_,_,.step (d:=r+b-(a+i)) (e:=1) h (by decide) (by omega) (by simp; omega)⟩
theorem zeros (hr : 0 < r) (_rb : r < b) (hs : OK b s) (h : Sub b r s t c)
    (z : 0 ∈ s++t) : r ∈ s++t ∨ r-1 ∈ s++t := by
  induction h with
  | nil => simp at z
  | @step l u a d i j h he hd eq ih =>
    have := (info h).1
    simp at hs z ⊢
    by_cases w : 0 ∈ l++u
    · have v := ih hs.2 w
      simp at v; grind
    simp at w
    have : j=0 ∨ j=1 := by omega
    rcases this with e|e <;> subst j <;> simp at eq <;> grind
theorem ones (h : Sub b 1 s t c) (g : 0 ∉ s++t) (f : 1 ∉ s++t) :
    S s + S t + c = b*s.length + 2*c := by
  induction h with
  | nil => simp [S]
  | @step l u a d i j h he hd eq ih =>
    simp at g f
    specialize ih (by simp; grind) (by simp; grind)
    have w : j=1 := by
      by_cases v : j=0
      · simp [v] at eq; omega
      omega
    subst j
    simp at eq

    simp [S,Nat.mul_add]
    grind

theorem repAdd (j n : Nat) : List.replicate (j+n) 1 = List.replicate j 1 ++ List.replicate n 1 := by
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.succ_add,List.replicate_succ,ih,List.replicate_succ,List.cons_append]
theorem product {k j : Nat} (hb : 1 < b) (hr : 0 < r) (rb : r < b)
    (o : OK b s) (h : Sub b r s t c)
    (e : k = (b-1)*V b s + r)
    (p : Pan b (k * R b (j+1+s.length))) : AllD b (r :: (r-c) :: (s++t)) := by
  obtain ⟨hc,ot,len,v⟩ := info h
  let u := List.replicate j r ++ (r-c)::t
  have lu : u.length = j+1+s.length := by simp [u,len]; omega
  have mid : R b (j+1+s.length) = R b j * b^(s.length+1) + (b^s.length + R b s.length) := by
    rw [← RS,show j+1+s.length=j+(s.length+1) by omega]
    unfold R
    rw [repAdd,VA,List.length_replicate]
  have low : V b u + V b s = r * R b (j+1+s.length) := by
    unfold u
    rw [VA,rep,V,List.length_cons,len,mid]
    have a := congrArg (fun w => w*b^s.length) (show r-c+c=r by omega)
    grind
  have val : V b (s++u) = k * R b (j+1+s.length) := by
    rw [VA,lu,e,← geom hb]
    grind
  rw [← val] at p
  have ou : OK b u := okA.mpr ⟨by simp [OK,List.mem_replicate]; grind,okC.mpr ⟨by omega,ot⟩⟩
  have w := padded hb (okA.mpr ⟨o,ou⟩) p
  intro i hi
  specialize w i hi
  simp [u,List.mem_replicate] at w ⊢
  grind

theorem short (hm : m ≥ 3) (eb : b=2*m) (hr : r > 0) (rb : r < b)
    (len : s.length+1=m) (o : OK b s) (h : Sub b r s t c)
    (a : AllD b (r :: (r-c) :: (s++t))) : False := by
  obtain ⟨hc,_,lt,_⟩ := info h
  obtain ⟨nd,sum⟩ := count a (by simp; omega)
  simp only [List.nodup_cons,List.mem_cons,not_or] at nd
  have ec : c=1 := by omega
  subst c
  by_cases w : r=1
  · subst r
    simp only [S,SA] at sum
    have q := ones h nd.2.1 nd.1.2
    have le : s.length = m-1 := by omega
    rw [eb] at sum
    rw [eb] at q
    have zz := congrArg (fun i => 2*m*i) len
    grind
  have z := a 0 (by omega)
  simp only [List.mem_cons] at z
  have z' : 0 ∈ s++t := by grind
  have := zeros hr rb o h z'
  grind

theorem rangeMem {i a : Nat} : i ∈ List.range' a n ↔ a ≤ i ∧ i < a+n := by
  simp [List.mem_range']
  constructor
  · rintro ⟨j,h,rfl⟩; omega
  · intro h; exact ⟨i-a,by omega,by omega⟩
theorem minTail {a : Nat} (hb : 1 < b) (ab : a+n ≤ b) (l : s.length=n)
    (nd : s.Nodup) (lo : ∀ i ∈ s, a ≤ i)
    (e : V b s ≤ V b (List.range' a n)) : s=List.range' a n := by
  induction n generalizing a s with
  | zero => simp_all
  | succ n ih =>
    cases s with
    | nil => simp at l
    | cons x u =>
      simp at l nd lo
      rw [List.range'_succ] at e ⊢
      have o : OK b (List.range' (a+1) n) := by
        intro i hi; rw [rangeMem] at hi; omega
      have h := headle hb (by simp [l]) o e
      have : x=a := by omega
      subst x
      rw [V,V,l,List.length_range'] at e
      rw [ih (by omega : a+1+n ≤ b) l nd.2 (by intro i hi; have := lo.2 i hi; grind) (by omega)]
theorem qMem (hm : m ≥ 3) {i : Nat} : i ∈ Q m ↔ i < m := by
  simp [Q]; omega
theorem qLen (hm : m ≥ 3) : (Q m).length=m := by simp [Q]; omega
theorem qOK (hm : m ≥ 3) (eb : b=2*m) : OK b (Q m) := by
  intro i hi; rw [qMem hm] at hi; omega
theorem subBound (h : Sub b r s t c) (lo : ∀ i ∈ s, i ≤ r) :
    c=0 ∧ ∀ i ∈ t, i ≤ r := by
  induction h with
  | nil => simp
  | @step l u a d i j h he hd eq ih =>
    simp at lo
    obtain ⟨rfl,w⟩ := ih lo.2
    simp
    have : j=0 ∨ j=1 := by omega
    rcases this with e|e <;> subst j <;> simp at eq ⊢ <;> grind
theorem longCase {i : Nat} (hm : m ≥ 3) (eb : b=2*m) (hr : r > 0) (rb : r < b)
    (l : s.length+2=m) (h : Sub b r s t i)
    (e : V b (1::0::s) ≤ V b (Q m))
    (a : AllD b (r :: (r-0) :: ((1::0::s)++(r-1)::(r-i)::t))) :
    1::0::s = Q m ∧ r=b-1 := by
  have hi := (info h).1
  have lt := (info h).2.2.1
  have f : AllD b ((1::0::s) ++ r::(r-1)::t) := by
    intro x hx
    specialize a x hx
    simp at a ⊢
    have : i=0 ∨ i=1 := by omega
    grind
  have nd := (List.nodup_append.mp (count f (by simp; omega)).1)
  have ns := nd.1
  simp only [List.nodup_cons,List.mem_cons,not_or] at ns
  have eq : 1::0::s = Q m := by
    unfold Q at *
    rw [V,V,V,V,List.length_cons,List.length_cons,List.length_range',
      show m-2=s.length by omega] at e
    have w := minTail (a:=2) (n:=m-2) (b:=b) (by omega) (by omega)
      (show s.length=m-2 by omega) ns.2.2 (by intro j hj; grind) (by rw [show m-2=s.length by omega]; omega)
    rw [w]
  have mr : m ≤ r := by
    apply Nat.le_of_not_gt
    intro w
    have u := (qMem hm).mpr w
    rw [← eq] at u
    exact nd.2.2 r u r (by simp) rfl
  have low : ∀ j ∈ s, j ≤ r := by
    intro j hj
    have w : j ∈ Q m := by rw [← eq]; simp [hj]
    rw [qMem hm] at w; omega
  have bound := (subBound h low).2
  have z := f (b-1) (by omega)
  rw [eq,List.mem_append,qMem hm] at z
  simp at z
  exact ⟨eq,by grind⟩

def K (b m : Nat) := (b-1)*(V b (Q m)+1)
theorem lower {k : Nat} (hm : m ≥ 3) (eb : b=2*m) (hk : 0 < k) (wk : Works b k) :
    K b m ≤ k := by
  apply Nat.le_of_not_gt
  intro bad
  have hb : 1 < b := by omega
  let q := (k-1)/(b-1)
  let d := (k-1)%(b-1)+1
  have hr : 0 < d := by unfold d; omega
  have rb : d < b := by
    have := Nat.mod_lt (k-1) (show 0 < b-1 by omega)
    unfold d; omega
  have ke : k=(b-1)*q+d := by
    unfold q d; have := Nat.div_add_mod (k-1) (b-1); omega
  unfold K at bad
  have le : q ≤ V b (Q m) := by
    apply Nat.le_of_not_gt; intro w
    have : (b-1)*(V b (Q m)+1) ≤ (b-1)*q := Nat.mul_le_mul_left (b-1) w
    omega
  have z := small hb (qOK hm eb)
  rw [qLen hm] at z
  obtain ⟨l,len,o,v⟩ := reprN hb (show q < b^m by omega)
  obtain ⟨N,w⟩ := wk
  cases l with
  | nil => simp at len; omega
  | cons a u =>
    simp only [List.length_cons] at len
    have av := headle (x:=a) (s:=u) (y:=1) (t:=0::List.range' 2 (m-2)) hb
      (by simp; omega) (okC.mp (qOK hm eb)).2 (show V b (a::u) ≤ V b (Q m) by omega)
    by_cases az : a=0
    · subst a
      obtain ⟨t,c,h⟩ := subEx hr rb (okC.mp o).2
      simp [V] at v
      exact short hm eb hr rb len (okC.mp o).2 h
        (product (j:=N) hb hr rb (okC.mp o).2 h (by rw [v]; exact ke) (w _ (by omega)))
    have : a=1 := by omega
    subst a
    cases u with
    | nil => simp at len; omega
    | cons x s =>
      simp only [List.length_cons] at len
      have ev : V b (1::x::s) ≤ V b (Q m) := by omega
      have ex := ev
      unfold Q at ex
      rw [V,V,V,List.length_cons,List.length_cons,List.length_range',show m-2=s.length by omega] at ex
      have xx := headle (x:=x) (s:=s) (y:=0) (t:=List.range' 2 (m-2)) hb
        (by simp; omega) (okC.mp (okC.mp (qOK hm eb)).2).2 (by rw [V,show m-2=s.length by omega]; omega)
      have : x=0 := by omega
      subst x
      obtain ⟨t,i,h⟩ := subEx hr rb (okC.mp (okC.mp o).2).2
      have hi := (info h).1
      have full : Sub b d (1::0::s) ((d-1)::(d-i)::t) 0 :=
        .step (.step (e:=0) h (by decide) (by omega) (by simp; omega))
          (by decide) (by omega) (by simp; omega)
      obtain ⟨eq,ed⟩ := longCase hm eb hr rb len h ev
        (product (j:=N) hb hr rb o full (by rw [v]; exact ke) (w _ (by omega)))
      rw [eq] at v
      rw [Nat.mul_add,Nat.mul_one,v] at bad
      omega



def comp (b : Nat) (s : Dig) := s.map (fun a => b-1-a)
theorem complement (h : OK b s) : OK b (comp b s) ∧
    V b (comp b s) + V b s + 1 = b^s.length := by
  induction s with
  | nil => simp [comp,OK,V]
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := okC.mp h
    obtain ⟨o,v⟩ := ih hl
    change OK b ((b-1-a)::comp b l) ∧ _
    refine ⟨okC.mpr ⟨by omega,o⟩,?_⟩
    have len : (comp b l).length = l.length := by simp [comp]
    change V b ((b-1-a)::comp b l) + _ + 1 = _
    rw [V,V,len,List.length_cons,Nat.pow_succ]
    have z := congrArg (fun u => u*b^l.length) (show b-1-a+a+1=b by omega)
    grind
theorem upperAt (hm : m ≥ 3) (eb : b=2*m) : ∀ L ≥ m, Pan b (K b m * R b L) := by
  intro L hl
  let u := List.replicate (L-m) 0 ++ Q m
  have len : u.length=L := by simp [u,qLen hm]; omega
  have o := qOK hm eb
  have ou : OK b u := okA.mpr ⟨by simp [OK,List.mem_replicate]; omega,o⟩
  obtain ⟨oc,v⟩ := complement ou
  have eq : V b u = V b (Q m) := by simp [u,VA,rep]
  rw [len,eq] at v
  have val : V b (Q m ++ comp b u) = K b m * R b L := by
    rw [VA,show (comp b u).length=L by simp [comp,len]]
    unfold K
    have := geom (show 1 < b by omega) L
    grind
  have cover : AllD b (Q m ++ comp b u) := by
    intro i hi
    rw [List.mem_append,qMem hm]
    by_cases w : i<m
    · exact .inl w
    right
    apply List.mem_map.mpr
    exact ⟨b-1-i,List.mem_append.mpr (.inr ((qMem hm).mpr (by omega))),by omega⟩
  exact ⟨1,(0::List.range' 2 (m-2)) ++ comp b u,by decide,okA.mpr ⟨o,oc⟩,val,cover⟩

theorem tailFormula (hb : 1 < b) (a n : Nat) :
    (b-1)*V b (List.range' a n) + (a+n) = a*b^n + R b n := by
  induction n generalizing a with
  | zero => simp [V,R]
  | succ n ih =>
    rw [List.range'_succ,V,List.length_range',RS,Nat.pow_succ]
    specialize ih (a+1)
    have z := congrArg (fun u => u*a*b^n) (show b-1+1=b by omega)
    grind
def formula (b m : Nat) := (b-2)*b^(m-1) + b^(m-2) + (b^m-1)/(b-1) + (m-1)
theorem closed (hm : m ≥ 3) (eb : b=2*m) : K b m = formula b m := by
  have hb : 1 < b := by omega
  have div : (b^m-1)/(b-1) = R b m := by
    rw [← geom hb, Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by omega)]
  have z := tailFormula hb 2 (m-2)
  have re : R b m = b^(m-1)+ (b^(m-2)+R b (m-2)) := by
    conv => lhs; rw [show m=m-2+1+1 by omega,RS,RS]
    rw [show m-2+1=m-1 by omega]
  unfold formula K Q
  rw [div,re,V,V,List.length_cons,List.length_range',show m-2+1=m-1 by omega]
  have w := congrArg (fun i => i*b^(m-1)) (show b-2+1=b-1 by omega)
  grind

theorem A277056_even (hm : 3 ≤ m) (eb : b = 2*m) :
    0 < formula b m ∧ Works b (formula b m) ∧
    ∀ k : Nat, 0 < k → Works b k → formula b m ≤ k := by
  rw [← closed hm eb]
  exact ⟨Nat.mul_pos (by omega : 0 < b-1) (Nat.succ_pos _), ⟨m, upperAt hm eb⟩,
    fun _ hk wk => lower hm eb hk wk⟩
theorem paper (hm : 3 ≤ m) (eb : b = 2*m) :
    0 < formula b m ∧
    (∀ L ≥ m, Pan b (formula b m * R b L)) ∧
    ∀ k : Nat, 0 < k → Works b k → formula b m ≤ k := by
  obtain ⟨pos, _, least⟩ := A277056_even hm eb
  exact ⟨pos, by rw [← closed hm eb]; exact upperAt hm eb, least⟩
#print axioms paper
end A277056
