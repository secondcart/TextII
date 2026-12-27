import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 25
Title "鎖の極大元は鎖の上界になる"

Introduction "
極大元より真に大きい元がないことから、すべての元がその下にあると言えるのはなぜでしょうか。第24問の比較が鍵です。

`Maximal P M` の証明 `hM` から、`hM.1` で `P M` が、`hM.2` で `P X` かつ `M ≤ X` なら `X ≤ M` が得られます。
"

/-- 鎖の極大元は鎖の上界になる。 -/
Statement (C : Set (Set (Fin 3))) (hC : IsChain (fun X Y : Set (Fin 3) => X ≤ Y) C) (M : Set (Fin 3)) (hM : Maximal (fun X => X ∈ C) M) : ∀ X ∈ C, X ⊆ M := by
  Hint "上から押さえたい鎖の元を一つ取ります。"
  Hint (hidden := true) "入力例　`intro X hX`"
  intro X hX
  Hint (strict := true) "第24問で二元を比較します。極大元の所属は `{hM}.1` にあります。"
  Hint (hidden := true) (strict := true) "入力例　`rcases TextII.choiceChainComparable {C} {hC} {X} {M} {hX} {hM}.1 with hXM | hMX`"
  rcases TextII.choiceChainComparable C hC X M hX hM.1 with hXM | hMX
  Hint "この向きの包含はそのまま使えます。"
  Hint (hidden := true) "入力例　`exact {hXM}`"
  exact hXM
  Hint "逆向きの包含が得られたら、`{hM}.2` で極大性を使います。"
  Hint (hidden := true) "入力例　`exact {hM}.2 {hX} {hMX}`"
  exact hM.2 hX hMX

NewDefinition Maximal
NewTheorem TextII.chainMaximalUpper
DisabledTheorem TextII.chainMaximalUpper

Conclusion "
### 証明を振り返る
鎖の元 `X` と極大元 `M` を比べ、`M ⊆ X` なら極大性から `X ⊆ M` も得ます。鎖ではすべての元を比較できるため、極大元が最大元になります。
"
