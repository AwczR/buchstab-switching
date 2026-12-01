import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk15

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem t_72 : (checkCellSlice inv128Val 15 8 4 ((chunk15.certs.drop 72).take 1) [] && checkCellF1Slice inv128Val 15 8 4 ((chunk15.certs.drop 72).take 1) && checkCellF1RoundedSlice inv128Val 15 8 4 ((chunk15.certs.drop 72).take 1)) = true := by decide +kernel
theorem swCC_15_72 : ∀ c ∈ ((chunk15.certs.drop 72).take 1), CellCheckValid inv128Val 15 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 3) ⟨16, rfl⟩ ⟨32, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_72).1).1
theorem swF1_15_72 : ∀ c ∈ ((chunk15.certs.drop 72).take 1), CellSmoothedF1Valid inv128Val 15 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 3) ⟨16, rfl⟩ ⟨32, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_72).1).2
theorem swF1R_15_72 : ∀ c ∈ ((chunk15.certs.drop 72).take 1), CellSmoothedF1RoundedValid inv128Val 15 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 3) ⟨16, rfl⟩ ⟨32, rfl⟩ ((Bool.and_eq_true _ _).mp t_72).2

private theorem t_73 : (checkCellSlice inv128Val 15 8 4 ((chunk15.certs.drop 73).take 1) [] && checkCellF1Slice inv128Val 15 8 4 ((chunk15.certs.drop 73).take 1) && checkCellF1RoundedSlice inv128Val 15 8 4 ((chunk15.certs.drop 73).take 1)) = true := by decide +kernel
theorem swCC_15_73 : ∀ c ∈ ((chunk15.certs.drop 73).take 1), CellCheckValid inv128Val 15 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 3) ⟨16, rfl⟩ ⟨32, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_73).1).1
theorem swF1_15_73 : ∀ c ∈ ((chunk15.certs.drop 73).take 1), CellSmoothedF1Valid inv128Val 15 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 3) ⟨16, rfl⟩ ⟨32, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_73).1).2
theorem swF1R_15_73 : ∀ c ∈ ((chunk15.certs.drop 73).take 1), CellSmoothedF1RoundedValid inv128Val 15 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 3) ⟨16, rfl⟩ ⟨32, rfl⟩ ((Bool.and_eq_true _ _).mp t_73).2

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
