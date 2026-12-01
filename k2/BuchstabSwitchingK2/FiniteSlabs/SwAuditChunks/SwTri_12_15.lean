import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk12

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem t_90 : (checkCellSlice inv128Val 12 8 8 ((chunk12.certs.drop 90).take 1) ((missIds_12.drop 90).take 1) && checkCellF1Slice inv128Val 12 8 8 ((chunk12.certs.drop 90).take 1) && checkCellF1RoundedSlice inv128Val 12 8 8 ((chunk12.certs.drop 90).take 1)) = true := by decide +kernel
theorem swCC_12_90 : ∀ c ∈ ((chunk12.certs.drop 90).take 1), CellCheckValid inv128Val 12 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_90).1).1
theorem swF1_12_90 : ∀ c ∈ ((chunk12.certs.drop 90).take 1), CellSmoothedF1Valid inv128Val 12 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_90).1).2
theorem swF1R_12_90 : ∀ c ∈ ((chunk12.certs.drop 90).take 1), CellSmoothedF1RoundedValid inv128Val 12 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ ((Bool.and_eq_true _ _).mp t_90).2

private theorem t_91 : (checkCellSlice inv128Val 12 8 8 ((chunk12.certs.drop 91).take 1) ((missIds_12.drop 91).take 1) && checkCellF1Slice inv128Val 12 8 8 ((chunk12.certs.drop 91).take 1) && checkCellF1RoundedSlice inv128Val 12 8 8 ((chunk12.certs.drop 91).take 1)) = true := by decide +kernel
theorem swCC_12_91 : ∀ c ∈ ((chunk12.certs.drop 91).take 1), CellCheckValid inv128Val 12 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_91).1).1
theorem swF1_12_91 : ∀ c ∈ ((chunk12.certs.drop 91).take 1), CellSmoothedF1Valid inv128Val 12 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_91).1).2
theorem swF1R_12_91 : ∀ c ∈ ((chunk12.certs.drop 91).take 1), CellSmoothedF1RoundedValid inv128Val 12 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ ((Bool.and_eq_true _ _).mp t_91).2

private theorem t_92 : (checkCellSlice inv128Val 12 8 8 ((chunk12.certs.drop 92).take 1) ((missIds_12.drop 92).take 1) && checkCellF1Slice inv128Val 12 8 8 ((chunk12.certs.drop 92).take 1) && checkCellF1RoundedSlice inv128Val 12 8 8 ((chunk12.certs.drop 92).take 1)) = true := by decide +kernel
theorem swCC_12_92 : ∀ c ∈ ((chunk12.certs.drop 92).take 1), CellCheckValid inv128Val 12 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_92).1).1
theorem swF1_12_92 : ∀ c ∈ ((chunk12.certs.drop 92).take 1), CellSmoothedF1Valid inv128Val 12 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_92).1).2
theorem swF1R_12_92 : ∀ c ∈ ((chunk12.certs.drop 92).take 1), CellSmoothedF1RoundedValid inv128Val 12 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ ((Bool.and_eq_true _ _).mp t_92).2

private theorem t_93 : (checkCellSlice inv128Val 12 8 8 ((chunk12.certs.drop 93).take 1) ((missIds_12.drop 93).take 1) && checkCellF1Slice inv128Val 12 8 8 ((chunk12.certs.drop 93).take 1) && checkCellF1RoundedSlice inv128Val 12 8 8 ((chunk12.certs.drop 93).take 1)) = true := by decide +kernel
theorem swCC_12_93 : ∀ c ∈ ((chunk12.certs.drop 93).take 1), CellCheckValid inv128Val 12 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_93).1).1
theorem swF1_12_93 : ∀ c ∈ ((chunk12.certs.drop 93).take 1), CellSmoothedF1Valid inv128Val 12 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_93).1).2
theorem swF1R_12_93 : ∀ c ∈ ((chunk12.certs.drop 93).take 1), CellSmoothedF1RoundedValid inv128Val 12 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ ((Bool.and_eq_true _ _).mp t_93).2

private theorem t_94 : (checkCellSlice inv128Val 12 8 8 ((chunk12.certs.drop 94).take 1) ((missIds_12.drop 94).take 1) && checkCellF1Slice inv128Val 12 8 8 ((chunk12.certs.drop 94).take 1) && checkCellF1RoundedSlice inv128Val 12 8 8 ((chunk12.certs.drop 94).take 1)) = true := by decide +kernel
theorem swCC_12_94 : ∀ c ∈ ((chunk12.certs.drop 94).take 1), CellCheckValid inv128Val 12 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_94).1).1
theorem swF1_12_94 : ∀ c ∈ ((chunk12.certs.drop 94).take 1), CellSmoothedF1Valid inv128Val 12 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_94).1).2
theorem swF1R_12_94 : ∀ c ∈ ((chunk12.certs.drop 94).take 1), CellSmoothedF1RoundedValid inv128Val 12 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 7) ⟨16, rfl⟩ ⟨16, rfl⟩ ((Bool.and_eq_true _ _).mp t_94).2

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
