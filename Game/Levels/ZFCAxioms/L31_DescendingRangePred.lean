import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 31
Title "降下列の値から次の項へ進む"

Introduction "
`s (n + 1) ∈ s n` が続く列を考えます。列の値全体を表す対象 `X` があるとき、第30問で問題にした「一段下りる」操作をどう実現できますか。
"

/-- 降下列の値から次の項へ進む。 -/
Statement {U : Type*} (E : U → U → Prop) (s : ℕ → U) (hStep : ∀ n : ℕ, E (s (n + 1)) (s n)) (X : U) (hX : ∀ z : U, E z X ↔ ∃ n : ℕ, z = s n) : ∀ x : U, E x X → ∃ y : U, E y X ∧ E y x := by
  Hint "`{X}` の任意の元を取り、その所属を仮定します。"
  Hint (hidden := true) "入力例　`intro x hx`"
  intro x hx
  Hint (strict := true) "`{hX}` の順方向から、その元が何番目に現れるかを取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases ({hX} {x}).mp {hx} with ⟨n, hn⟩`"
  rcases (hX x).mp hx with ⟨n, hn⟩
  Hint "どの項なら、いまの項への所属が `{hStep}` から分かりますか。"
  Hint (hidden := true) "入力例　`refine ⟨{s} ({n} + 1), ?_, ?_⟩`"
  refine ⟨s (n + 1), ?_, ?_⟩
  Hint "選んだ項が列の値であることを、番号と反射律で示しましょう。"
  Hint (hidden := true) "入力例　`exact ({hX} ({s} ({n} + 1))).mpr ⟨{n} + 1, rfl⟩`"
  exact (hX (s (n + 1))).mpr ⟨n + 1, rfl⟩
  Hint "残った所属の右側を、列の項に書き換えます。"
  Hint (hidden := true) "入力例　`rw [{hn}]`"
  rw [hn]
  Hint "降下の仮定に、いま使っている番号を渡してください。"
  Hint (hidden := true) "入力例　`exact {hStep} {n}`"
  exact hStep n

NewTheorem TextII.descendingRangePred
DisabledTheorem TextII.descendingRangePred

Conclusion "
### 証明を振り返る
`x ∈ X` ならある `n` で `x = s n` です。次の項 `s (n + 1)` も `X` に入り、降下の条件から `x` にも属します。`x` に対応する番号が一意に決まる必要はありません。
"
