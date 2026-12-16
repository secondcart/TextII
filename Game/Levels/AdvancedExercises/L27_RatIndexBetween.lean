import Game.Topics.AdvancedExercises

open Set

World "AdvancedExercises"
Level 27
Title "異なる実数の間に現れる列挙の添字"

Introduction "
有理数に番号を付け、実数と各有理数の大小を二値列に記録します。二つの異なる実数の間には有理数があるので、ある番号で二列に違いが現れます。

有理数の稠密性は本問が使用を認めている定理です。
"

/-- 異なる実数の間に現れる列挙の添字。 -/
Statement {x y : ℝ} (hxy : x < y) : ∃ n : ℕ, x < (TextII.ratEnum n : ℝ) ∧ (TextII.ratEnum n : ℝ) < y := by
  Hint (strict := true) "有理数の稠密性から二つの実数の間の有理数を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`rcases exists_rat_btwn {hxy} with ⟨q,hx,hy⟩`"
  rcases exists_rat_btwn hxy with ⟨q,hx,hy⟩
  Hint (strict := true) "列挙の全射性からその有理数の添字を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`rcases TextII.ratEnumSurj {q} with ⟨n,hn⟩`"
  rcases TextII.ratEnumSurj q with ⟨n,hn⟩
  Hint (strict := true) "添字を証人にします。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨{n}, ?_⟩`"
  refine ⟨n, ?_⟩
  Hint (strict := true) "有理数の等式で書き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`rw [{hn}]`"
  rw [hn]
  Hint (strict := true) "目標は `{x} < ↑{q} ∧ ↑{q} < {y}` です。二つの不等式をまとめます。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨{hx},{hy}⟩`"
  exact ⟨hx,hy⟩

NewTheorem TextII.ratEnumSurj exists_rat_btwn

Conclusion "
### 証明を振り返る
x < y なら稠密性によりその間に有理数があります。列挙の全射性でその番号を取ると、x と y を見分ける比較位置が見つかります。
"
