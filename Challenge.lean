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
variable {b m n r x y : Nat} {s t : Dig}
def formula (b m : Nat) := (b-2)*b^(m-1) + b^(m-2) + (b^m-1)/(b-1) + (m-1)
theorem paper (hm : 3 ≤ m) (eb : b = 2*m) :
    0 < formula b m ∧
    (∀ L ≥ m, Pan b (formula b m * R b L)) ∧
    ∀ k : Nat, 0 < k → Works b k → formula b m ≤ k := by
  sorry
end A277056
