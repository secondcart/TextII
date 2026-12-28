import Game.Topics.BasicExercises

open Set

namespace TextII.World28

/- 第11問
二つの入力を false と true で表します。終域を一点にすると全射です。
終域を Bool に広げても同じ値を返すようにして、二つの等式を別々に検査します。 -/
def toPoint (_ : Bool) : Unit := ()
def constantBit (_ : Bool) : Bool := false

example (T : Set Unit) : toPoint '' (toPoint ⁻¹' T) = T := by
  apply reviewImagePreimageOfSurj
  intro y
  cases y
  exact ⟨false, rfl⟩

theorem collision {β : Type} (f : Bool → β) (h : f false = f true) :
    f '' (({false} : Set Bool) ∩ {true}) ≠ f '' {false} ∩ f '' {true} := by
  intro he
  have hy : f false ∈ f '' {false} ∩ f '' {true} :=
    ⟨⟨false, rfl, rfl⟩, ⟨true, rfl, h.symm⟩⟩
  rw [← he] at hy
  rcases hy with ⟨x, ⟨hx, hx'⟩, _⟩
  have hft : false = true :=
    (Set.mem_singleton_iff.mp hx).symm.trans (Set.mem_singleton_iff.mp hx')
  cases hft

example : toPoint '' (({false} : Set Bool) ∩ {true}) ≠ toPoint '' {false} ∩ toPoint '' {true} :=
  collision toPoint rfl

example : constantBit '' (({false} : Set Bool) ∩ {true}) ≠
    constantBit '' {false} ∩ constantBit '' {true} :=
  collision constantBit rfl

example : constantBit '' (constantBit ⁻¹' {true}) ≠ ({true} : Set Bool) := by
  intro he
  have hy : true ∈ ({true} : Set Bool) := rfl
  rw [← he] at hy
  rcases hy with ⟨x, _, hx⟩
  change false = true at hx
  cases hx

-- 第20問　整数の二つの列と奇数番・偶数番の対応を、すべての正の n で確認します。
example (n : PosNat) : ((parityMap (n, false)).val : ℤ) = intCode ((n.val : ℤ) - 1) := by
  have hn := n.property
  rw [(parityMapValues n).1]
  unfold intCode
  rw [ite_eq_left (by omega)]
  omega

example (n : PosNat) : ((parityMap (n, true)).val : ℤ) = intCode (-(n.val : ℤ)) := by
  have hn := n.property
  rw [(parityMapValues n).2]
  unfold intCode
  rw [ite_eq_right (by omega)]
  omega

-- 第21・22問　infer_instance の探索結果を確認します。
section
variable (n : ℕ)
-- 有限な位置ごとに有限個の選択肢があることから、関数型の有限性が従います。
#synth Finite (Fin n → Bool)
-- 位置が有限個なら各位置での可算性も使えます。最後に長さを添字にした依存和を取ります。
#synth Countable (Fin n → Bool)
#synth Countable BinaryWords
end

-- 第28問　通常の Lean では generalizing r によって比較相手を任意に保てます。
example : Function.Injective binaryCode := by
  intro l r h
  induction l generalizing r with
  | nil => exact binaryCodeNil r h
  | cons b l ih => exact binaryCodeStep b l ih r h

-- 長さ0の列は一つ。長さを記録する型は依存和型。
example : BinaryWords := ⟨0, Fin.elim0⟩
#eval binaryCode []
#eval binaryCode [false]
#eval binaryCode [true]
#eval binaryCode [false, true]
#eval binaryCode [true, false]

-- 第29問　正の符号の偶奇から先頭を決め、残りの符号が小さくなることを使います。
example : [[], [false], [true], [false, false], [true, false], [false, true], [true, true]].map
    binaryCode = [0, 1, 2, 3, 4, 5, 6] := by rfl

theorem binaryCodeSurjective : Function.Surjective binaryCode := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hz : m = 0
    · exact ⟨[], hz.symm⟩
    by_cases ho : m % 2 = 1
    · rcases ih ((m - 1) / 2) (by omega) with ⟨l, hl⟩
      refine ⟨false :: l, ?_⟩
      change 2 * binaryCode l + 1 = m
      rw [hl]
      omega
    · rcases ih ((m - 2) / 2) (by omega) with ⟨l, hl⟩
      refine ⟨true :: l, ?_⟩
      change 2 * binaryCode l + 2 = m
      rw [hl]
      omega

example : Function.Bijective binaryCode := ⟨binaryCodeInj, binaryCodeSurjective⟩

-- 第32問　排中律を使わず、同値の順方向から先に否定を作る別解です。
theorem withoutCases {U : Type*} (E : U → U → Prop) :
    ¬ ∃ R : U, ∀ x : U, E x R ↔ ¬ E x x := by
  rintro ⟨R, hR⟩
  have hself := hR R
  have hn : ¬ E R R := by
    intro hm
    exact hself.mp hm hm
  exact hn (hself.mpr hn)

-- 論理的な翻訳と、翻訳した命題の証明を区別する。
#check reviewRationalSquareLogical
#check parityBijective
#check negAddEquiv

-- 依存するライブラリの証明も含む出力です。各証明で明示的に使った原理と区別します。
#print axioms binaryCodeInj
#print axioms binaryWordsCountable
#print axioms paritySurj
#print axioms binaryCodeSurjective
#print axioms russellImpossible
#print axioms withoutCases
#print axioms negNotMonotone

end TextII.World28
