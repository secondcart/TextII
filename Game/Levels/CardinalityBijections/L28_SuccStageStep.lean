import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 28
Title "自然数の例：Aₙ₊₁ の形"

Introduction "
f と g にどちらも後者写像を使うと、一往復で番号は 2 増えます。最初に届かない点から何が生成されるか調べます。

Aₙ が2nだけからなると仮定し、二回後続写像を適用した集合を求めます。
"

/-- 自然数の例：Aₙ₊₁ の形。 -/
Statement (n : ℕ) (ih : TextII.sbStage Nat.succ Nat.succ n = ({2 * n} : Set ℕ)) : TextII.sbStage Nat.succ Nat.succ (n + 1) = ({2 * (n + 1)} : Set ℕ) := by
  Hint (strict := true) "集合の外延性を使います。"
  Hint (hidden := true) (strict := true) "入力例　`apply Set.ext`"
  apply Set.ext
  Hint (strict := true) "任意の a について所属を比較します。"
  Hint (hidden := true) (strict := true) "入力例　`intro a`"
  intro a
  Hint (strict := true) "像の所属条件と一点集合の所属条件を展開します。"
  Hint (hidden := true) (strict := true) "入力例　`simp only [TextII.sbStage, Set.mem_image, Set.mem_singleton_iff, Function.comp_apply]`"
  simp only [TextII.sbStage, Set.mem_image, Set.mem_singleton_iff, Function.comp_apply]
  Hint (strict := true) "帰納法の仮定を使います。"
  Hint (hidden := true) (strict := true) "入力例　`rw [{ih}]`"
  rw [ih]
  Hint (strict := true) "同値を二方向に分けます。最初は `(∃ x ∈ \{2 * {n}}, x.succ.succ = {a}) → {a} = 2 * ({n} + 1)` です。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "左辺の存在命題を仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "証人と所属、等号を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ⟨x, hx, heq⟩`"
  rcases h with ⟨x, hx, heq⟩
  Hint (strict := true) "一点集合への所属を等号に変換します。途中で使う `{x} = 2 * {n}` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hx' : {x} = 2 * {n} := Set.mem_singleton_iff.mp {hx}`"
  have hx' : x = 2 * n := Set.mem_singleton_iff.mp hx
  Hint (strict := true) "二回後続を取った値を計算します。"
  Hint (hidden := true) (strict := true) "入力例　`omega`"
  omega
  Hint (strict := true) "逆方向では {a} の値の等号を仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro ha`"
  intro ha
  Hint (strict := true) "2n を証人に選びます。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨2 * {n}, ?_, ?_⟩`"
  refine ⟨2 * n, ?_, ?_⟩
  Hint (strict := true) "証人が一点集合に属することを示します。"
  Hint (hidden := true) (strict := true) "入力例　`exact Set.mem_singleton_iff.mpr rfl`"
  exact Set.mem_singleton_iff.mpr rfl
  Hint (strict := true) "合成後の値の等号を示します。"
  Hint (hidden := true) (strict := true) "入力例　`omega`"
  omega

NewTheorem TextII.succStageZero

Conclusion "
### 証明を振り返る
後続写像を二度使うと数は 2 増えます。第 n 段階が 2n だけなら、次の段階は 2n + 2、つまり 2(n + 1) だけです。
"
