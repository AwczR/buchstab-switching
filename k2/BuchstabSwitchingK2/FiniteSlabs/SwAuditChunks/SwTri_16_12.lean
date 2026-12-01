import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk16

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem t_72 : (checkCellSlice inv128Val 16 2 4 ((chunk16.certs.drop 72).take 1) [] && checkCellF1Slice inv128Val 16 2 4 ((chunk16.certs.drop 72).take 1) && checkCellF1RoundedSlice inv128Val 16 2 4 ((chunk16.certs.drop 72).take 1)) = true := by decide +kernel
theorem swCC_16_72 : ∀ c ∈ ((chunk16.certs.drop 72).take 1), CellCheckValid inv128Val 16 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 1) (Nat.zero_lt_succ 3) ⟨64, rfl⟩ ⟨32, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_72).1).1
theorem swF1_16_72 : ∀ c ∈ ((chunk16.certs.drop 72).take 1), CellSmoothedF1Valid inv128Val 16 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 1) (Nat.zero_lt_succ 3) ⟨64, rfl⟩ ⟨32, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_72).1).2
theorem swF1R_16_72 : ∀ c ∈ ((chunk16.certs.drop 72).take 1), CellSmoothedF1RoundedValid inv128Val 16 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 1) (Nat.zero_lt_succ 3) ⟨64, rfl⟩ ⟨32, rfl⟩ ((Bool.and_eq_true _ _).mp t_72).2

private theorem t_73 : (checkCellSlice inv128Val 16 4 2 ((chunk16.certs.drop 73).take 1) [] && checkCellF1Slice inv128Val 16 4 2 ((chunk16.certs.drop 73).take 1) && checkCellF1RoundedSlice inv128Val 16 4 2 ((chunk16.certs.drop 73).take 1)) = true := by decide +kernel
theorem swCC_16_73 : ∀ c ∈ ((chunk16.certs.drop 73).take 1), CellCheckValid inv128Val 16 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_73).1).1
theorem swF1_16_73 : ∀ c ∈ ((chunk16.certs.drop 73).take 1), CellSmoothedF1Valid inv128Val 16 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_73).1).2
theorem swF1R_16_73 : ∀ c ∈ ((chunk16.certs.drop 73).take 1), CellSmoothedF1RoundedValid inv128Val 16 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ ((Bool.and_eq_true _ _).mp t_73).2

private theorem t_74 : (checkCellSlice inv128Val 16 4 2 ((chunk16.certs.drop 74).take 1) [] && checkCellF1Slice inv128Val 16 4 2 ((chunk16.certs.drop 74).take 1) && checkCellF1RoundedSlice inv128Val 16 4 2 ((chunk16.certs.drop 74).take 1)) = true := by decide +kernel
theorem swCC_16_74 : ∀ c ∈ ((chunk16.certs.drop 74).take 1), CellCheckValid inv128Val 16 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_74).1).1
theorem swF1_16_74 : ∀ c ∈ ((chunk16.certs.drop 74).take 1), CellSmoothedF1Valid inv128Val 16 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_74).1).2
theorem swF1R_16_74 : ∀ c ∈ ((chunk16.certs.drop 74).take 1), CellSmoothedF1RoundedValid inv128Val 16 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ ((Bool.and_eq_true _ _).mp t_74).2

private theorem t_75 : (checkCellSlice inv128Val 16 2 4 ((chunk16.certs.drop 75).take 1) [] && checkCellF1Slice inv128Val 16 2 4 ((chunk16.certs.drop 75).take 1) && checkCellF1RoundedSlice inv128Val 16 2 4 ((chunk16.certs.drop 75).take 1)) = true := by decide +kernel
theorem swCC_16_75 : ∀ c ∈ ((chunk16.certs.drop 75).take 1), CellCheckValid inv128Val 16 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 1) (Nat.zero_lt_succ 3) ⟨64, rfl⟩ ⟨32, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_75).1).1
theorem swF1_16_75 : ∀ c ∈ ((chunk16.certs.drop 75).take 1), CellSmoothedF1Valid inv128Val 16 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 1) (Nat.zero_lt_succ 3) ⟨64, rfl⟩ ⟨32, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_75).1).2
theorem swF1R_16_75 : ∀ c ∈ ((chunk16.certs.drop 75).take 1), CellSmoothedF1RoundedValid inv128Val 16 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 1) (Nat.zero_lt_succ 3) ⟨64, rfl⟩ ⟨32, rfl⟩ ((Bool.and_eq_true _ _).mp t_75).2

private theorem t_76 : (checkCellSlice inv128Val 16 4 2 ((chunk16.certs.drop 76).take 1) [] && checkCellF1Slice inv128Val 16 4 2 ((chunk16.certs.drop 76).take 1) && checkCellF1RoundedSlice inv128Val 16 4 2 ((chunk16.certs.drop 76).take 1)) = true := by decide +kernel
theorem swCC_16_76 : ∀ c ∈ ((chunk16.certs.drop 76).take 1), CellCheckValid inv128Val 16 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_76).1).1
theorem swF1_16_76 : ∀ c ∈ ((chunk16.certs.drop 76).take 1), CellSmoothedF1Valid inv128Val 16 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_76).1).2
theorem swF1R_16_76 : ∀ c ∈ ((chunk16.certs.drop 76).take 1), CellSmoothedF1RoundedValid inv128Val 16 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ ((Bool.and_eq_true _ _).mp t_76).2

private theorem t_77 : (checkCellSlice inv128Val 16 4 2 ((chunk16.certs.drop 77).take 1) [] && checkCellF1Slice inv128Val 16 4 2 ((chunk16.certs.drop 77).take 1) && checkCellF1RoundedSlice inv128Val 16 4 2 ((chunk16.certs.drop 77).take 1)) = true := by decide +kernel
theorem swCC_16_77 : ∀ c ∈ ((chunk16.certs.drop 77).take 1), CellCheckValid inv128Val 16 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_77).1).1
theorem swF1_16_77 : ∀ c ∈ ((chunk16.certs.drop 77).take 1), CellSmoothedF1Valid inv128Val 16 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_77).1).2
theorem swF1R_16_77 : ∀ c ∈ ((chunk16.certs.drop 77).take 1), CellSmoothedF1RoundedValid inv128Val 16 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 3) (Nat.zero_lt_succ 1) ⟨32, rfl⟩ ⟨64, rfl⟩ ((Bool.and_eq_true _ _).mp t_77).2

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
