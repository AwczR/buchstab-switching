import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk03

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem t_90 : (checkCellSlice inv128Val 3 32 32 ((chunk03.certs.drop 90).take 1) ((missIds_03.drop 90).take 1) && checkCellF1RoundedSlice inv128Val 3 32 32 ((chunk03.certs.drop 90).take 1)) = true := by decide +kernel
theorem swCC_03_90 : ∀ c ∈ ((chunk03.certs.drop 90).take 1), CellCheckValid inv128Val 3 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_90).1
theorem swF1R_03_90 : ∀ c ∈ ((chunk03.certs.drop 90).take 1), CellSmoothedF1RoundedValid inv128Val 3 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_90).2

private theorem t_91 : (checkCellSlice inv128Val 3 32 32 ((chunk03.certs.drop 91).take 1) ((missIds_03.drop 91).take 1) && checkCellF1RoundedSlice inv128Val 3 32 32 ((chunk03.certs.drop 91).take 1)) = true := by decide +kernel
theorem swCC_03_91 : ∀ c ∈ ((chunk03.certs.drop 91).take 1), CellCheckValid inv128Val 3 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_91).1
theorem swF1R_03_91 : ∀ c ∈ ((chunk03.certs.drop 91).take 1), CellSmoothedF1RoundedValid inv128Val 3 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_91).2

private theorem t_92 : (checkCellSlice inv128Val 3 64 32 ((chunk03.certs.drop 92).take 1) ((missIds_03.drop 92).take 1) && checkCellF1RoundedSlice inv128Val 3 64 32 ((chunk03.certs.drop 92).take 1)) = true := by decide +kernel
theorem swCC_03_92 : ∀ c ∈ ((chunk03.certs.drop 92).take 1), CellCheckValid inv128Val 3 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_92).1
theorem swF1R_03_92 : ∀ c ∈ ((chunk03.certs.drop 92).take 1), CellSmoothedF1RoundedValid inv128Val 3 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_92).2

private theorem t_93 : (checkCellSlice inv128Val 3 32 32 ((chunk03.certs.drop 93).take 1) ((missIds_03.drop 93).take 1) && checkCellF1RoundedSlice inv128Val 3 32 32 ((chunk03.certs.drop 93).take 1)) = true := by decide +kernel
theorem swCC_03_93 : ∀ c ∈ ((chunk03.certs.drop 93).take 1), CellCheckValid inv128Val 3 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_93).1
theorem swF1R_03_93 : ∀ c ∈ ((chunk03.certs.drop 93).take 1), CellSmoothedF1RoundedValid inv128Val 3 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_93).2

private theorem t_94 : (checkCellSlice inv128Val 3 64 32 ((chunk03.certs.drop 94).take 1) ((missIds_03.drop 94).take 1) && checkCellF1RoundedSlice inv128Val 3 64 32 ((chunk03.certs.drop 94).take 1)) = true := by decide +kernel
theorem swCC_03_94 : ∀ c ∈ ((chunk03.certs.drop 94).take 1), CellCheckValid inv128Val 3 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_94).1
theorem swF1R_03_94 : ∀ c ∈ ((chunk03.certs.drop 94).take 1), CellSmoothedF1RoundedValid inv128Val 3 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_94).2

private theorem t_95 : (checkCellSlice inv128Val 3 64 32 ((chunk03.certs.drop 95).take 1) ((missIds_03.drop 95).take 1) && checkCellF1RoundedSlice inv128Val 3 64 32 ((chunk03.certs.drop 95).take 1)) = true := by decide +kernel
theorem swCC_03_95 : ∀ c ∈ ((chunk03.certs.drop 95).take 1), CellCheckValid inv128Val 3 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_95).1
theorem swF1R_03_95 : ∀ c ∈ ((chunk03.certs.drop 95).take 1), CellSmoothedF1RoundedValid inv128Val 3 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_95).2

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
