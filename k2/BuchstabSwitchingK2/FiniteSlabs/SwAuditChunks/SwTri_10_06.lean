import BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks.SwF1RoundedCore
import BuchstabSwitchingK2.FiniteSlabs.Certs.Chunk10

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
open BuchstabSwitchingK2.FiniteSlabs

private theorem t_36 : (checkCellSlice inv128Val 10 16 16 ((chunk10.certs.drop 36).take 1) ((missIds_10.drop 36).take 1) && checkCellF1Slice inv128Val 10 16 16 ((chunk10.certs.drop 36).take 1) && checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 36).take 1)) = true := by decide +kernel
theorem swCC_10_36 : ∀ c ∈ ((chunk10.certs.drop 36).take 1), CellCheckValid inv128Val 10 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_36).1).1
theorem swF1_10_36 : ∀ c ∈ ((chunk10.certs.drop 36).take 1), CellSmoothedF1Valid inv128Val 10 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_36).1).2
theorem swF1R_10_36 : ∀ c ∈ ((chunk10.certs.drop 36).take 1), CellSmoothedF1RoundedValid inv128Val 10 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_36).2

private theorem t_37 : (checkCellSlice inv128Val 10 16 16 ((chunk10.certs.drop 37).take 1) ((missIds_10.drop 37).take 1) && checkCellF1Slice inv128Val 10 16 16 ((chunk10.certs.drop 37).take 1) && checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 37).take 1)) = true := by decide +kernel
theorem swCC_10_37 : ∀ c ∈ ((chunk10.certs.drop 37).take 1), CellCheckValid inv128Val 10 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_37).1).1
theorem swF1_10_37 : ∀ c ∈ ((chunk10.certs.drop 37).take 1), CellSmoothedF1Valid inv128Val 10 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_37).1).2
theorem swF1R_10_37 : ∀ c ∈ ((chunk10.certs.drop 37).take 1), CellSmoothedF1RoundedValid inv128Val 10 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_37).2

private theorem t_38 : (checkCellSlice inv128Val 10 16 16 ((chunk10.certs.drop 38).take 1) ((missIds_10.drop 38).take 1) && checkCellF1Slice inv128Val 10 16 16 ((chunk10.certs.drop 38).take 1) && checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 38).take 1)) = true := by decide +kernel
theorem swCC_10_38 : ∀ c ∈ ((chunk10.certs.drop 38).take 1), CellCheckValid inv128Val 10 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_38).1).1
theorem swF1_10_38 : ∀ c ∈ ((chunk10.certs.drop 38).take 1), CellSmoothedF1Valid inv128Val 10 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_38).1).2
theorem swF1R_10_38 : ∀ c ∈ ((chunk10.certs.drop 38).take 1), CellSmoothedF1RoundedValid inv128Val 10 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_38).2

private theorem t_39 : (checkCellSlice inv128Val 10 16 16 ((chunk10.certs.drop 39).take 1) ((missIds_10.drop 39).take 1) && checkCellF1Slice inv128Val 10 16 16 ((chunk10.certs.drop 39).take 1) && checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 39).take 1)) = true := by decide +kernel
theorem swCC_10_39 : ∀ c ∈ ((chunk10.certs.drop 39).take 1), CellCheckValid inv128Val 10 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_39).1).1
theorem swF1_10_39 : ∀ c ∈ ((chunk10.certs.drop 39).take 1), CellSmoothedF1Valid inv128Val 10 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_39).1).2
theorem swF1R_10_39 : ∀ c ∈ ((chunk10.certs.drop 39).take 1), CellSmoothedF1RoundedValid inv128Val 10 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_39).2

private theorem t_40 : (checkCellSlice inv128Val 10 16 16 ((chunk10.certs.drop 40).take 1) ((missIds_10.drop 40).take 1) && checkCellF1Slice inv128Val 10 16 16 ((chunk10.certs.drop 40).take 1) && checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 40).take 1)) = true := by decide +kernel
theorem swCC_10_40 : ∀ c ∈ ((chunk10.certs.drop 40).take 1), CellCheckValid inv128Val 10 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_40).1).1
theorem swF1_10_40 : ∀ c ∈ ((chunk10.certs.drop 40).take 1), CellSmoothedF1Valid inv128Val 10 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_40).1).2
theorem swF1R_10_40 : ∀ c ∈ ((chunk10.certs.drop 40).take 1), CellSmoothedF1RoundedValid inv128Val 10 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_40).2

private theorem t_41 : (checkCellSlice inv128Val 10 16 16 ((chunk10.certs.drop 41).take 1) ((missIds_10.drop 41).take 1) && checkCellF1Slice inv128Val 10 16 16 ((chunk10.certs.drop 41).take 1) && checkCellF1RoundedSlice inv128Val 10 16 16 ((chunk10.certs.drop 41).take 1)) = true := by decide +kernel
theorem swCC_10_41 : ∀ c ∈ ((chunk10.certs.drop 41).take 1), CellCheckValid inv128Val 10 c :=
  checkCellSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_41).1).1
theorem swF1_10_41 : ∀ c ∈ ((chunk10.certs.drop 41).take 1), CellSmoothedF1Valid inv128Val 10 c :=
  checkCellF1Slice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp t_41).1).2
theorem swF1R_10_41 : ∀ c ∈ ((chunk10.certs.drop 41).take 1), CellSmoothedF1RoundedValid inv128Val 10 c :=
  checkCellF1RoundedSlice_mem_valid (Nat.zero_lt_succ 15) (Nat.zero_lt_succ 15) ⟨8, rfl⟩ ⟨8, rfl⟩ ((Bool.and_eq_true _ _).mp t_41).2

end BuchstabSwitchingK2.FiniteSlabs.SwAuditChunks
