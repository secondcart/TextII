import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 27
Title "異なる実数の間に現れる列挙の添字"

Introduction "
二つの実数の間にある有理数を、第26問の列の中で見つけられるでしょうか。

実数の間に有理数があるという稠密性は、Mathlib の `exists_rat_btwn` を使います。第19回第46問で考えた有理数どうしの間隔から、両端を実数に広げた形です。
"

/-- 異なる実数の間に現れる列挙の添字。 -/
Statement {x y : ℝ} (hxy : x < y) : ∃ n : ℕ, x < (TextII.ratEnum n : ℝ) ∧ (TextII.ratEnum n : ℝ) < y := by
  Hint (strict := true) "`{hxy}` に稠密性を使い、間の有理数と両側の不等式を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases exists_rat_btwn {hxy} with ⟨q,hx,hy⟩`"
  rcases exists_rat_btwn hxy with ⟨q,hx,hy⟩
  Hint (strict := true) "`{q}` が現れる位置を第26問の全射性から取り出しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`rcases TextII.ratEnumSurj {q} with ⟨n,hn⟩`"
  rcases TextII.ratEnumSurj q with ⟨n,hn⟩
  Hint "見つかった位置を存在の証人にします。"
  Hint (hidden := true) "入力例　`refine ⟨{n}, ?_⟩`"
  refine ⟨n, ?_⟩
  Hint "`{hn}` を使って列の値を `{q}` に書き換えます。"
  Hint (hidden := true) "入力例　`rw [{hn}]`"
  rw [hn]
  Hint "最初に得た `{hx}` と `{hy}` を一組にします。"
  Hint (hidden := true) "入力例　`exact ⟨{hx},{hy}⟩`"
  exact ⟨hx,hy⟩

NewTheorem TextII.ratEnumSurj exists_rat_btwn

Conclusion "
### 証明を振り返る
稠密性で有理数を見つけ、全射性でその番号を見つけました。その番号で二つの実数を同じ有理数と比べられます。
"
