import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk16

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem t_54 : (checkCellSlice inv128Val 16 2 4 ((chunk16.certs.drop 54).take 1) [] && checkCellF1Slice inv128Val 16 2 4 ((chunk16.certs.drop 54).take 1) && checkCellF1RoundedSlice inv128Val 16 2 4 ((chunk16.certs.drop 54).take 1)) = true := by decide +kernel
theorem swCC_16_54 : ∀ c ∈ ((chunk16.certs.drop 54).take 1), CellCheckValid inv128Val 16 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 1) (Nat.zero_lt_succ 3) ⟨64, rfl⟩ ⟨32, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_54).1).1
theorem swF1_16_54 : ∀ c ∈ ((chunk16.certs.drop 54).take 1), CellSmoothedF1Valid inv128Val 16 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 1) (Nat.zero_lt_succ 3) ⟨64, rfl⟩ ⟨32, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_54).1).2
theorem swF1R_16_54 : ∀ c ∈ ((chunk16.certs.drop 54).take 1), CellSmoothedF1RoundedValid inv128Val 16 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 1) (Nat.zero_lt_succ 3) ⟨64, rfl⟩ ⟨32, rfl⟩ ((Bool.and_eq_true _ _).mp t_54).2

private theorem t_55 : (checkCellSlice inv128Val 16 2 4 ((chunk16.certs.drop 55).take 1) [] && checkCellF1Slice inv128Val 16 2 4 ((chunk16.certs.drop 55).take 1) && checkCellF1RoundedSlice inv128Val 16 2 4 ((chunk16.certs.drop 55).take 1)) = true := by decide +kernel
theorem swCC_16_55 : ∀ c ∈ ((chunk16.certs.drop 55).take 1), CellCheckValid inv128Val 16 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 1) (Nat.zero_lt_succ 3) ⟨64, rfl⟩ ⟨32, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_55).1).1
theorem swF1_16_55 : ∀ c ∈ ((chunk16.certs.drop 55).take 1), CellSmoothedF1Valid inv128Val 16 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 1) (Nat.zero_lt_succ 3) ⟨64, rfl⟩ ⟨32, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_55).1).2
theorem swF1R_16_55 : ∀ c ∈ ((chunk16.certs.drop 55).take 1), CellSmoothedF1RoundedValid inv128Val 16 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 1) (Nat.zero_lt_succ 3) ⟨64, rfl⟩ ⟨32, rfl⟩ ((Bool.and_eq_true _ _).mp t_55).2

private theorem t_56 : (checkCellSlice inv128Val 16 2 4 ((chunk16.certs.drop 56).take 1) [] && checkCellF1Slice inv128Val 16 2 4 ((chunk16.certs.drop 56).take 1) && checkCellF1RoundedSlice inv128Val 16 2 4 ((chunk16.certs.drop 56).take 1)) = true := by decide +kernel
theorem swCC_16_56 : ∀ c ∈ ((chunk16.certs.drop 56).take 1), CellCheckValid inv128Val 16 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 1) (Nat.zero_lt_succ 3) ⟨64, rfl⟩ ⟨32, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_56).1).1
theorem swF1_16_56 : ∀ c ∈ ((chunk16.certs.drop 56).take 1), CellSmoothedF1Valid inv128Val 16 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 1) (Nat.zero_lt_succ 3) ⟨64, rfl⟩ ⟨32, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_56).1).2
theorem swF1R_16_56 : ∀ c ∈ ((chunk16.certs.drop 56).take 1), CellSmoothedF1RoundedValid inv128Val 16 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 1) (Nat.zero_lt_succ 3) ⟨64, rfl⟩ ⟨32, rfl⟩ ((Bool.and_eq_true _ _).mp t_56).2

private theorem t_57 : (checkCellSlice inv128Val 16 2 4 ((chunk16.certs.drop 57).take 1) [] && checkCellF1Slice inv128Val 16 2 4 ((chunk16.certs.drop 57).take 1) && checkCellF1RoundedSlice inv128Val 16 2 4 ((chunk16.certs.drop 57).take 1)) = true := by decide +kernel
theorem swCC_16_57 : ∀ c ∈ ((chunk16.certs.drop 57).take 1), CellCheckValid inv128Val 16 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 1) (Nat.zero_lt_succ 3) ⟨64, rfl⟩ ⟨32, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_57).1).1
theorem swF1_16_57 : ∀ c ∈ ((chunk16.certs.drop 57).take 1), CellSmoothedF1Valid inv128Val 16 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 1) (Nat.zero_lt_succ 3) ⟨64, rfl⟩ ⟨32, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_57).1).2
theorem swF1R_16_57 : ∀ c ∈ ((chunk16.certs.drop 57).take 1), CellSmoothedF1RoundedValid inv128Val 16 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 1) (Nat.zero_lt_succ 3) ⟨64, rfl⟩ ⟨32, rfl⟩ ((Bool.and_eq_true _ _).mp t_57).2

private theorem t_58 : (checkCellSlice inv128Val 16 2 4 ((chunk16.certs.drop 58).take 1) [] && checkCellF1Slice inv128Val 16 2 4 ((chunk16.certs.drop 58).take 1) && checkCellF1RoundedSlice inv128Val 16 2 4 ((chunk16.certs.drop 58).take 1)) = true := by decide +kernel
theorem swCC_16_58 : ∀ c ∈ ((chunk16.certs.drop 58).take 1), CellCheckValid inv128Val 16 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 1) (Nat.zero_lt_succ 3) ⟨64, rfl⟩ ⟨32, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_58).1).1
theorem swF1_16_58 : ∀ c ∈ ((chunk16.certs.drop 58).take 1), CellSmoothedF1Valid inv128Val 16 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 1) (Nat.zero_lt_succ 3) ⟨64, rfl⟩ ⟨32, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_58).1).2
theorem swF1R_16_58 : ∀ c ∈ ((chunk16.certs.drop 58).take 1), CellSmoothedF1RoundedValid inv128Val 16 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 1) (Nat.zero_lt_succ 3) ⟨64, rfl⟩ ⟨32, rfl⟩ ((Bool.and_eq_true _ _).mp t_58).2

private theorem t_59 : (checkCellSlice inv128Val 16 4 2 ((chunk16.certs.drop 59).take 1) [] && checkCellF1Slice inv128Val 16 4 2 ((chunk16.certs.drop 59).take 1) && checkCellF1RoundedSlice inv128Val 16 4 2 ((chunk16.certs.drop 59).take 1)) = true := by decide +kernel
theorem swCC_16_59 : ∀ c ∈ ((chunk16.certs.drop 59).take 1), CellCheckValid inv128Val 16 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_59).1).1
theorem swF1_16_59 : ∀ c ∈ ((chunk16.certs.drop 59).take 1), CellSmoothedF1Valid inv128Val 16 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_59).1).2
theorem swF1R_16_59 : ∀ c ∈ ((chunk16.certs.drop 59).take 1), CellSmoothedF1RoundedValid inv128Val 16 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ ((Bool.and_eq_true _ _).mp t_59).2

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
