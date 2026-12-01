import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk15

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem t_48 : (checkCellSlice inv128Val 15 8 4 ((chunk15.certs.drop 48).take 1) [] && checkCellF1Slice inv128Val 15 8 4 ((chunk15.certs.drop 48).take 1) && checkCellF1RoundedSlice inv128Val 15 8 4 ((chunk15.certs.drop 48).take 1)) = true := by decide +kernel
theorem swCC_15_48 : ∀ c ∈ ((chunk15.certs.drop 48).take 1), CellCheckValid inv128Val 15 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 3) ⟨16, rfl⟩ ⟨32, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_48).1).1
theorem swF1_15_48 : ∀ c ∈ ((chunk15.certs.drop 48).take 1), CellSmoothedF1Valid inv128Val 15 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 3) ⟨16, rfl⟩ ⟨32, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_48).1).2
theorem swF1R_15_48 : ∀ c ∈ ((chunk15.certs.drop 48).take 1), CellSmoothedF1RoundedValid inv128Val 15 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 3) ⟨16, rfl⟩ ⟨32, rfl⟩ ((Bool.and_eq_true _ _).mp t_48).2

private theorem t_49 : (checkCellSlice inv128Val 15 8 4 ((chunk15.certs.drop 49).take 1) [] && checkCellF1Slice inv128Val 15 8 4 ((chunk15.certs.drop 49).take 1) && checkCellF1RoundedSlice inv128Val 15 8 4 ((chunk15.certs.drop 49).take 1)) = true := by decide +kernel
theorem swCC_15_49 : ∀ c ∈ ((chunk15.certs.drop 49).take 1), CellCheckValid inv128Val 15 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 3) ⟨16, rfl⟩ ⟨32, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_49).1).1
theorem swF1_15_49 : ∀ c ∈ ((chunk15.certs.drop 49).take 1), CellSmoothedF1Valid inv128Val 15 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 3) ⟨16, rfl⟩ ⟨32, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_49).1).2
theorem swF1R_15_49 : ∀ c ∈ ((chunk15.certs.drop 49).take 1), CellSmoothedF1RoundedValid inv128Val 15 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 3) ⟨16, rfl⟩ ⟨32, rfl⟩ ((Bool.and_eq_true _ _).mp t_49).2

private theorem t_50 : (checkCellSlice inv128Val 15 8 4 ((chunk15.certs.drop 50).take 1) [] && checkCellF1Slice inv128Val 15 8 4 ((chunk15.certs.drop 50).take 1) && checkCellF1RoundedSlice inv128Val 15 8 4 ((chunk15.certs.drop 50).take 1)) = true := by decide +kernel
theorem swCC_15_50 : ∀ c ∈ ((chunk15.certs.drop 50).take 1), CellCheckValid inv128Val 15 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 3) ⟨16, rfl⟩ ⟨32, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_50).1).1
theorem swF1_15_50 : ∀ c ∈ ((chunk15.certs.drop 50).take 1), CellSmoothedF1Valid inv128Val 15 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 3) ⟨16, rfl⟩ ⟨32, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_50).1).2
theorem swF1R_15_50 : ∀ c ∈ ((chunk15.certs.drop 50).take 1), CellSmoothedF1RoundedValid inv128Val 15 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 3) ⟨16, rfl⟩ ⟨32, rfl⟩ ((Bool.and_eq_true _ _).mp t_50).2

private theorem t_51 : (checkCellSlice inv128Val 15 8 4 ((chunk15.certs.drop 51).take 1) [] && checkCellF1Slice inv128Val 15 8 4 ((chunk15.certs.drop 51).take 1) && checkCellF1RoundedSlice inv128Val 15 8 4 ((chunk15.certs.drop 51).take 1)) = true := by decide +kernel
theorem swCC_15_51 : ∀ c ∈ ((chunk15.certs.drop 51).take 1), CellCheckValid inv128Val 15 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 3) ⟨16, rfl⟩ ⟨32, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_51).1).1
theorem swF1_15_51 : ∀ c ∈ ((chunk15.certs.drop 51).take 1), CellSmoothedF1Valid inv128Val 15 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 3) ⟨16, rfl⟩ ⟨32, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_51).1).2
theorem swF1R_15_51 : ∀ c ∈ ((chunk15.certs.drop 51).take 1), CellSmoothedF1RoundedValid inv128Val 15 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 3) ⟨16, rfl⟩ ⟨32, rfl⟩ ((Bool.and_eq_true _ _).mp t_51).2

private theorem t_52 : (checkCellSlice inv128Val 15 8 4 ((chunk15.certs.drop 52).take 1) [] && checkCellF1Slice inv128Val 15 8 4 ((chunk15.certs.drop 52).take 1) && checkCellF1RoundedSlice inv128Val 15 8 4 ((chunk15.certs.drop 52).take 1)) = true := by decide +kernel
theorem swCC_15_52 : ∀ c ∈ ((chunk15.certs.drop 52).take 1), CellCheckValid inv128Val 15 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 3) ⟨16, rfl⟩ ⟨32, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_52).1).1
theorem swF1_15_52 : ∀ c ∈ ((chunk15.certs.drop 52).take 1), CellSmoothedF1Valid inv128Val 15 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 3) ⟨16, rfl⟩ ⟨32, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_52).1).2
theorem swF1R_15_52 : ∀ c ∈ ((chunk15.certs.drop 52).take 1), CellSmoothedF1RoundedValid inv128Val 15 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 3) ⟨16, rfl⟩ ⟨32, rfl⟩ ((Bool.and_eq_true _ _).mp t_52).2

private theorem t_53 : (checkCellSlice inv128Val 15 8 4 ((chunk15.certs.drop 53).take 1) [] && checkCellF1Slice inv128Val 15 8 4 ((chunk15.certs.drop 53).take 1) && checkCellF1RoundedSlice inv128Val 15 8 4 ((chunk15.certs.drop 53).take 1)) = true := by decide +kernel
theorem swCC_15_53 : ∀ c ∈ ((chunk15.certs.drop 53).take 1), CellCheckValid inv128Val 15 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 3) ⟨16, rfl⟩ ⟨32, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_53).1).1
theorem swF1_15_53 : ∀ c ∈ ((chunk15.certs.drop 53).take 1), CellSmoothedF1Valid inv128Val 15 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 3) ⟨16, rfl⟩ ⟨32, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_53).1).2
theorem swF1R_15_53 : ∀ c ∈ ((chunk15.certs.drop 53).take 1), CellSmoothedF1RoundedValid inv128Val 15 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 3) ⟨16, rfl⟩ ⟨32, rfl⟩ ((Bool.and_eq_true _ _).mp t_53).2

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
