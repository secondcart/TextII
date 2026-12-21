import Game.Topics.CardinalityBijections

open Set

World "CardinalityBijections"
Level 28
Title "自然数の例：Aₙ₊₁ の形"

Introduction "
第27問の出発点から一往復するとどうなりますか。ある段階が一点集合だと仮定し、次の段階に入る元を両方向の包含で確かめましょう。
"

/-- 自然数の例：Aₙ₊₁ の形。 -/
Statement (n : ℕ) (ih : TextII.sbStage Nat.succ Nat.succ n = ({2 * n} : Set ℕ)) : TextII.sbStage Nat.succ Nat.succ (n + 1) = ({2 * (n + 1)} : Set ℕ) := by
  Hint "外延性で、任意の自然数が両辺に属する条件を比べましょう。"
  Hint (hidden := true) "入力例　`ext a`"
  ext a
  Hint "像の所属条件と一点集合の所属条件を展開します。"
  Hint (hidden := true) "入力例　`simp only [TextII.sbStage, Set.mem_image, Set.mem_singleton_iff, Function.comp_apply]`"
  simp only [TextII.sbStage, Set.mem_image, Set.mem_singleton_iff, Function.comp_apply]
  Hint "帰納法の仮定を使います。"
  Hint (hidden := true) "入力例　`rw [{ih}]`"
  rw [ih]
  Hint "二つの向きを別々に示します。まず像に入る元の値を求めましょう。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "左辺の存在命題を仮定します。"
  Hint (hidden := true) "入力例　`intro h`"
  intro h
  Hint "証人と所属、等号を取り出します。"
  Hint (hidden := true) "入力例　`rcases {h} with ⟨x, hx, heq⟩`"
  rcases h with ⟨x, hx, heq⟩
  Hint (strict := true) "一点集合への所属を等号に変換します。"
  Hint (hidden := true) (strict := true) "入力例　`have hx' : {x} = 2 * {n} := Set.mem_singleton_iff.mp {hx}`"
  have hx' : x = 2 * n := Set.mem_singleton_iff.mp hx
  Hint "二回後続を取った値を計算します。"
  Hint (hidden := true) "入力例　`omega`"
  omega
  Hint "逆方向では {a} の値の等号を仮定します。"
  Hint (hidden := true) "入力例　`intro ha`"
  intro ha
  Hint "一往復して {a} に届くには、直前の段階のどの元から出発すればよいでしょうか。"
  Hint (hidden := true) "入力例　`refine ⟨2 * {n}, ?_, ?_⟩`"
  refine ⟨2 * n, ?_, ?_⟩
  Hint "証人が一点集合に属することを示します。"
  Hint (hidden := true) "入力例　`exact Set.mem_singleton_iff.mpr rfl`"
  exact Set.mem_singleton_iff.mpr rfl
  Hint "合成後の値の等号を示します。"
  Hint (hidden := true) "入力例　`omega`"
  omega

NewTheorem TextII.succStageZero

Conclusion "
### 証明を振り返る
後続写像を二度使うと数は 2 増えます。Aₙ の唯一の元 `2 * n` は `2 * (n + 1)` に写ります。これが次の段階のすべての元を尽くし、実際にその点へ届くことも確認できました。
"
