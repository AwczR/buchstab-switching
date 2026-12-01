import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk10

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem t_48 : (checkCellSlice inv128Val 10 16 16 ((chunk10.certs.drop 48).take 1) ((missIds_10.drop 48).take 1) && checkCellF1Slice inv128Val 10 16 16 ((chunk10.certs.drop 48).take 1) && checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 48).take 1)) = true := by decide +kernel
theorem swCC_10_48 : ∀ c ∈ ((chunk10.certs.drop 48).take 1), CellCheckValid inv128Val 10 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_48).1).1
theorem swF1_10_48 : ∀ c ∈ ((chunk10.certs.drop 48).take 1), CellSmoothedF1Valid inv128Val 10 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_48).1).2
theorem swF1R_10_48 : ∀ c ∈ ((chunk10.certs.drop 48).take 1), CellSmoothedF1RoundedValid inv128Val 10 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_48).2

private theorem t_49 : (checkCellSlice inv128Val 10 16 16 ((chunk10.certs.drop 49).take 1) ((missIds_10.drop 49).take 1) && checkCellF1Slice inv128Val 10 16 16 ((chunk10.certs.drop 49).take 1) && checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 49).take 1)) = true := by decide +kernel
theorem swCC_10_49 : ∀ c ∈ ((chunk10.certs.drop 49).take 1), CellCheckValid inv128Val 10 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_49).1).1
theorem swF1_10_49 : ∀ c ∈ ((chunk10.certs.drop 49).take 1), CellSmoothedF1Valid inv128Val 10 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_49).1).2
theorem swF1R_10_49 : ∀ c ∈ ((chunk10.certs.drop 49).take 1), CellSmoothedF1RoundedValid inv128Val 10 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_49).2

private theorem t_50 : (checkCellSlice inv128Val 10 16 16 ((chunk10.certs.drop 50).take 1) ((missIds_10.drop 50).take 1) && checkCellF1Slice inv128Val 10 16 16 ((chunk10.certs.drop 50).take 1) && checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 50).take 1)) = true := by decide +kernel
theorem swCC_10_50 : ∀ c ∈ ((chunk10.certs.drop 50).take 1), CellCheckValid inv128Val 10 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_50).1).1
theorem swF1_10_50 : ∀ c ∈ ((chunk10.certs.drop 50).take 1), CellSmoothedF1Valid inv128Val 10 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_50).1).2
theorem swF1R_10_50 : ∀ c ∈ ((chunk10.certs.drop 50).take 1), CellSmoothedF1RoundedValid inv128Val 10 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_50).2

private theorem t_51 : (checkCellSlice inv128Val 10 16 16 ((chunk10.certs.drop 51).take 1) ((missIds_10.drop 51).take 1) && checkCellF1Slice inv128Val 10 16 16 ((chunk10.certs.drop 51).take 1) && checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 51).take 1)) = true := by decide +kernel
theorem swCC_10_51 : ∀ c ∈ ((chunk10.certs.drop 51).take 1), CellCheckValid inv128Val 10 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_51).1).1
theorem swF1_10_51 : ∀ c ∈ ((chunk10.certs.drop 51).take 1), CellSmoothedF1Valid inv128Val 10 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_51).1).2
theorem swF1R_10_51 : ∀ c ∈ ((chunk10.certs.drop 51).take 1), CellSmoothedF1RoundedValid inv128Val 10 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_51).2

private theorem t_52 : (checkCellSlice inv128Val 10 16 16 ((chunk10.certs.drop 52).take 1) ((missIds_10.drop 52).take 1) && checkCellF1Slice inv128Val 10 16 16 ((chunk10.certs.drop 52).take 1) && checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 52).take 1)) = true := by decide +kernel
theorem swCC_10_52 : ∀ c ∈ ((chunk10.certs.drop 52).take 1), CellCheckValid inv128Val 10 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_52).1).1
theorem swF1_10_52 : ∀ c ∈ ((chunk10.certs.drop 52).take 1), CellSmoothedF1Valid inv128Val 10 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_52).1).2
theorem swF1R_10_52 : ∀ c ∈ ((chunk10.certs.drop 52).take 1), CellSmoothedF1RoundedValid inv128Val 10 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_52).2

private theorem t_53 : (checkCellSlice inv128Val 10 16 16 ((chunk10.certs.drop 53).take 1) ((missIds_10.drop 53).take 1) && checkCellF1Slice inv128Val 10 16 16 ((chunk10.certs.drop 53).take 1) && checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 53).take 1)) = true := by decide +kernel
theorem swCC_10_53 : ∀ c ∈ ((chunk10.certs.drop 53).take 1), CellCheckValid inv128Val 10 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_53).1).1
theorem swF1_10_53 : ∀ c ∈ ((chunk10.certs.drop 53).take 1), CellSmoothedF1Valid inv128Val 10 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_53).1).2
theorem swF1R_10_53 : ∀ c ∈ ((chunk10.certs.drop 53).take 1), CellSmoothedF1RoundedValid inv128Val 10 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_53).2

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
