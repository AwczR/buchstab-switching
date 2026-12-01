import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk14

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem t_72 : (checkCellSlice inv128Val 14 8 8 ((chunk14.certs.drop 72).take 1) [] && checkCellF1Slice inv128Val 14 8 8 ((chunk14.certs.drop 72).take 1) && checkCellF1RoundedSlice inv128Val 14 8 8 ((chunk14.certs.drop 72).take 1)) = true := by decide +kernel
theorem swCC_14_72 : ∀ c ∈ ((chunk14.certs.drop 72).take 1), CellCheckValid inv128Val 14 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_72).1).1
theorem swF1_14_72 : ∀ c ∈ ((chunk14.certs.drop 72).take 1), CellSmoothedF1Valid inv128Val 14 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_72).1).2
theorem swF1R_14_72 : ∀ c ∈ ((chunk14.certs.drop 72).take 1), CellSmoothedF1RoundedValid inv128Val 14 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ ((Bool.and_eq_true _ _).mp t_72).2

private theorem t_73 : (checkCellSlice inv128Val 14 8 8 ((chunk14.certs.drop 73).take 1) [] && checkCellF1Slice inv128Val 14 8 8 ((chunk14.certs.drop 73).take 1) && checkCellF1RoundedSlice inv128Val 14 8 8 ((chunk14.certs.drop 73).take 1)) = true := by decide +kernel
theorem swCC_14_73 : ∀ c ∈ ((chunk14.certs.drop 73).take 1), CellCheckValid inv128Val 14 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_73).1).1
theorem swF1_14_73 : ∀ c ∈ ((chunk14.certs.drop 73).take 1), CellSmoothedF1Valid inv128Val 14 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_73).1).2
theorem swF1R_14_73 : ∀ c ∈ ((chunk14.certs.drop 73).take 1), CellSmoothedF1RoundedValid inv128Val 14 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ ((Bool.and_eq_true _ _).mp t_73).2

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
