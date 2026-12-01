import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk11

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem t_66 : (checkCellSlice inv128Val 11 8 16 ((chunk11.certs.drop 66).take 1) ((missIds_11.drop 66).take 1) && checkCellF1Slice inv128Val 11 8 16 ((chunk11.certs.drop 66).take 1) && checkCellF1RoundedSlice inv128Val 11 8 16 ((chunk11.certs.drop 66).take 1)) = true := by decide +kernel
theorem swCC_11_66 : ∀ c ∈ ((chunk11.certs.drop 66).take 1), CellCheckValid inv128Val 11 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_66).1).1
theorem swF1_11_66 : ∀ c ∈ ((chunk11.certs.drop 66).take 1), CellSmoothedF1Valid inv128Val 11 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_66).1).2
theorem swF1R_11_66 : ∀ c ∈ ((chunk11.certs.drop 66).take 1), CellSmoothedF1RoundedValid inv128Val 11 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_66).2

private theorem t_67 : (checkCellSlice inv128Val 11 8 16 ((chunk11.certs.drop 67).take 1) ((missIds_11.drop 67).take 1) && checkCellF1Slice inv128Val 11 8 16 ((chunk11.certs.drop 67).take 1) && checkCellF1RoundedSlice inv128Val 11 8 16 ((chunk11.certs.drop 67).take 1)) = true := by decide +kernel
theorem swCC_11_67 : ∀ c ∈ ((chunk11.certs.drop 67).take 1), CellCheckValid inv128Val 11 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_67).1).1
theorem swF1_11_67 : ∀ c ∈ ((chunk11.certs.drop 67).take 1), CellSmoothedF1Valid inv128Val 11 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_67).1).2
theorem swF1R_11_67 : ∀ c ∈ ((chunk11.certs.drop 67).take 1), CellSmoothedF1RoundedValid inv128Val 11 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_67).2

private theorem t_68 : (checkCellSlice inv128Val 11 8 16 ((chunk11.certs.drop 68).take 1) ((missIds_11.drop 68).take 1) && checkCellF1Slice inv128Val 11 8 16 ((chunk11.certs.drop 68).take 1) && checkCellF1RoundedSlice inv128Val 11 8 16 ((chunk11.certs.drop 68).take 1)) = true := by decide +kernel
theorem swCC_11_68 : ∀ c ∈ ((chunk11.certs.drop 68).take 1), CellCheckValid inv128Val 11 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_68).1).1
theorem swF1_11_68 : ∀ c ∈ ((chunk11.certs.drop 68).take 1), CellSmoothedF1Valid inv128Val 11 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_68).1).2
theorem swF1R_11_68 : ∀ c ∈ ((chunk11.certs.drop 68).take 1), CellSmoothedF1RoundedValid inv128Val 11 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_68).2

private theorem t_69 : (checkCellSlice inv128Val 11 8 16 ((chunk11.certs.drop 69).take 1) ((missIds_11.drop 69).take 1) && checkCellF1Slice inv128Val 11 8 16 ((chunk11.certs.drop 69).take 1) && checkCellF1RoundedSlice inv128Val 11 8 16 ((chunk11.certs.drop 69).take 1)) = true := by decide +kernel
theorem swCC_11_69 : ∀ c ∈ ((chunk11.certs.drop 69).take 1), CellCheckValid inv128Val 11 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_69).1).1
theorem swF1_11_69 : ∀ c ∈ ((chunk11.certs.drop 69).take 1), CellSmoothedF1Valid inv128Val 11 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_69).1).2
theorem swF1R_11_69 : ∀ c ∈ ((chunk11.certs.drop 69).take 1), CellSmoothedF1RoundedValid inv128Val 11 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_69).2

private theorem t_70 : (checkCellSlice inv128Val 11 8 16 ((chunk11.certs.drop 70).take 1) ((missIds_11.drop 70).take 1) && checkCellF1Slice inv128Val 11 8 16 ((chunk11.certs.drop 70).take 1) && checkCellF1RoundedSlice inv128Val 11 8 16 ((chunk11.certs.drop 70).take 1)) = true := by decide +kernel
theorem swCC_11_70 : ∀ c ∈ ((chunk11.certs.drop 70).take 1), CellCheckValid inv128Val 11 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_70).1).1
theorem swF1_11_70 : ∀ c ∈ ((chunk11.certs.drop 70).take 1), CellSmoothedF1Valid inv128Val 11 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_70).1).2
theorem swF1R_11_70 : ∀ c ∈ ((chunk11.certs.drop 70).take 1), CellSmoothedF1RoundedValid inv128Val 11 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_70).2

private theorem t_71 : (checkCellSlice inv128Val 11 8 16 ((chunk11.certs.drop 71).take 1) ((missIds_11.drop 71).take 1) && checkCellF1Slice inv128Val 11 8 16 ((chunk11.certs.drop 71).take 1) && checkCellF1RoundedSlice inv128Val 11 8 16 ((chunk11.certs.drop 71).take 1)) = true := by decide +kernel
theorem swCC_11_71 : ∀ c ∈ ((chunk11.certs.drop 71).take 1), CellCheckValid inv128Val 11 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_71).1).1
theorem swF1_11_71 : ∀ c ∈ ((chunk11.certs.drop 71).take 1), CellSmoothedF1Valid inv128Val 11 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_71).1).2
theorem swF1R_11_71 : ∀ c ∈ ((chunk11.certs.drop 71).take 1), CellSmoothedF1RoundedValid inv128Val 11 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 7) (Nat.zero_lt_succ 15) ⟨16, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_71).2

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
