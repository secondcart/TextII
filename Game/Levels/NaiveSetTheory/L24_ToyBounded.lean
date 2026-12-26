import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 24
Title "二対象の模型　絞り込んでも変わらない例"

Introduction "
第23問ではどちらの対象も自分に属しませんでした。`A` を `true` とすると、自己所属する元を除いた後も `true` を結果に選べるでしょうか。
"

/-- 二対象の模型　絞り込んでも変わらない例。 -/
Statement : TextII.BoundedRussellSpec TextII.toyMem true true := by
  Hint "限定条件は、どの対象についても成り立つ同値です。まず調べる対象を固定します。"
  Hint (hidden := true) "入力例　`intro x`"
  intro x
  Hint "出発点も結果も `true` です。所属から二条件を作る向きと、所属に戻す向きに分けます。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "`{x}` が結果の `true` に属すると仮定します。"
  Hint (hidden := true) "入力例　`intro hx`"
  intro hx
  Hint "`{hx}` に、第23問で得た `{x}` の自己所属の否定を添えましょう。"
  Hint (hidden := true) "入力例　`exact ⟨{hx}, TextII.toyNoSelf {x}⟩`"
  exact ⟨hx, TextII.toyNoSelf x⟩
  Hint "今度は、範囲への所属と自己所属の否定をまとめて受け取ります。"
  Hint (hidden := true) "入力例　`intro hx`"
  intro hx
  Hint "`{hx}` のどちらの成分が `{x}` の `true` への所属ですか。"
  Hint (hidden := true) "入力例　`exact {hx}.1`"
  exact hx.1

NewTheorem TextII.toyBounded
DisabledTheorem TextII.toyBounded

Conclusion "
### 証明を振り返る
`true` の唯一の元 `false` は自分自身に属しません。絞り込みで取り除く元がないので、出発点と同じ `true` が限定条件を満たします。
"
