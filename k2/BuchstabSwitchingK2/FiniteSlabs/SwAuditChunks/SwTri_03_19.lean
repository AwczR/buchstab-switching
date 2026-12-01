import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk03

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem t_114 : (checkCellSlice inv128Val 3 64 32 ((chunk03.certs.drop 114).take 1) ((missIds_03.drop 114).take 1) && checkCellF1RoundedSlice inv128Val 3 64 32 ((chunk03.certs.drop 114).take 1)) = true := by decide +kernel
theorem swCC_03_114 : ∀ c ∈ ((chunk03.certs.drop 114).take 1), CellCheckValid inv128Val 3 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_114).1
theorem swF1R_03_114 : ∀ c ∈ ((chunk03.certs.drop 114).take 1), CellSmoothedF1RoundedValid inv128Val 3 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 63) (Nat.zero_lt_succ 31) ⟨2, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_114).2

private theorem t_115 : (checkCellSlice inv128Val 3 32 32 ((chunk03.certs.drop 115).take 1) ((missIds_03.drop 115).take 1) && checkCellF1RoundedSlice inv128Val 3 32 32 ((chunk03.certs.drop 115).take 1)) = true := by decide +kernel
theorem swCC_03_115 : ∀ c ∈ ((chunk03.certs.drop 115).take 1), CellCheckValid inv128Val 3 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_115).1
theorem swF1R_03_115 : ∀ c ∈ ((chunk03.certs.drop 115).take 1), CellSmoothedF1RoundedValid inv128Val 3 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_115).2

private theorem t_116 : (checkCellSlice inv128Val 3 32 32 ((chunk03.certs.drop 116).take 1) ((missIds_03.drop 116).take 1) && checkCellF1RoundedSlice inv128Val 3 32 32 ((chunk03.certs.drop 116).take 1)) = true := by decide +kernel
theorem swCC_03_116 : ∀ c ∈ ((chunk03.certs.drop 116).take 1), CellCheckValid inv128Val 3 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_116).1
theorem swF1R_03_116 : ∀ c ∈ ((chunk03.certs.drop 116).take 1), CellSmoothedF1RoundedValid inv128Val 3 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_116).2

private theorem t_117 : (checkCellSlice inv128Val 3 32 32 ((chunk03.certs.drop 117).take 1) ((missIds_03.drop 117).take 1) && checkCellF1RoundedSlice inv128Val 3 32 32 ((chunk03.certs.drop 117).take 1)) = true := by decide +kernel
theorem swCC_03_117 : ∀ c ∈ ((chunk03.certs.drop 117).take 1), CellCheckValid inv128Val 3 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_117).1
theorem swF1R_03_117 : ∀ c ∈ ((chunk03.certs.drop 117).take 1), CellSmoothedF1RoundedValid inv128Val 3 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_117).2

private theorem t_118 : (checkCellSlice inv128Val 3 32 32 ((chunk03.certs.drop 118).take 1) ((missIds_03.drop 118).take 1) && checkCellF1RoundedSlice inv128Val 3 32 32 ((chunk03.certs.drop 118).take 1)) = true := by decide +kernel
theorem swCC_03_118 : ∀ c ∈ ((chunk03.certs.drop 118).take 1), CellCheckValid inv128Val 3 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_118).1
theorem swF1R_03_118 : ∀ c ∈ ((chunk03.certs.drop 118).take 1), CellSmoothedF1RoundedValid inv128Val 3 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_118).2

private theorem t_119 : (checkCellSlice inv128Val 3 32 32 ((chunk03.certs.drop 119).take 1) ((missIds_03.drop 119).take 1) && checkCellF1RoundedSlice inv128Val 3 32 32 ((chunk03.certs.drop 119).take 1)) = true := by decide +kernel
theorem swCC_03_119 : ∀ c ∈ ((chunk03.certs.drop 119).take 1), CellCheckValid inv128Val 3 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_119).1
theorem swF1R_03_119 : ∀ c ∈ ((chunk03.certs.drop 119).take 1), CellSmoothedF1RoundedValid inv128Val 3 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 31) (Nat.zero_lt_succ 31) ⟨4, rfl⟩ ⟨4, rfl⟩ ((Bool.and_eq_true _ _).mp t_119).2

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
