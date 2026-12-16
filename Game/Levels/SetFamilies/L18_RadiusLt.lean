import Game.Topics.SetFamilies

World "SetFamilies"
Level 18
Title "任意の正の実数より小さい 1/n を選ぶ"

Introduction "
1/r より大きい正の自然数 n を選びます。正の分母を払うと 1 < n*r になり、これを 1/n < r に戻します。分母の正性を忘れないでください。
"

/-- 任意の正の実数より小さい 1/n を選ぶ。 -/
Statement (r : ℝ) (hr : 0 < r) : ∃ n : TextII.PositiveIndex, TextII.radius n < r := by
  Hint (strict := true) "1/n を r より小さくするには n を 1/r より大きく選びます。先ほどの存在定理に 1/r を入れます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases TextII.existsPositiveIndexGt (1 / {r}) with ⟨n, hn⟩`"
  rcases TextII.existsPositiveIndexGt (1 / r) with ⟨n, hn⟩
  Hint (strict := true) "後で分母を払えるように、選んだ正の添字の値が実数としても正であることを用意します。"
  Hint (hidden := true) (strict := true) "入力例　`have hnpos : 0 < ({n}.val : ℝ) := TextII.indexCastPos {n}`"
  have hnpos : 0 < (n.val : ℝ) := TextII.indexCastPos n
  Hint (strict := true) "r は正なので、1/r < n の両辺に r を掛けると 1 < n r が得られます。"
  Hint (hidden := true) (strict := true) "入力例　`have hmul : 1 < ({n}.val : ℝ) * {r} := (div_lt_iff₀ {hr}).mp {hn}`"
  have hmul : 1 < (n.val : ℝ) * r := (div_lt_iff₀ hr).mp hn
  Hint (strict := true) "半径を小さくする候補には、最初に選んだ添字を使います。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨{n}, ?_⟩`"
  refine ⟨n, ?_⟩
  Hint (strict := true) "半径を添字の逆数に戻して、どの分母を払えばよいか確認します。"
  Hint (hidden := true) (strict := true) "入力例　`change 1 / ({n}.val : ℝ) < {r}`"
  change 1 / (n.val : ℝ) < r
  Hint (strict := true) "添字の値は正です。分母を払った不等式を示す方へ進みます。"
  Hint (hidden := true) (strict := true) "入力例　`apply (div_lt_iff₀ {hnpos}).mpr`"
  apply (div_lt_iff₀ hnpos).mpr
  Hint (strict := true) "用意した不等式では積の順序が逆です。右辺の二つの因子を入れ替えましょう。"
  Hint (hidden := true) (strict := true) "入力例　`rw [mul_comm {r} ({n}.val : ℝ)]`"
  rw [mul_comm r (n.val : ℝ)]
  Hint (strict := true) "最初の不等式から作った 1 < n r が、いま必要な評価です。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hmul}`"
  exact hmul

NewTheorem div_lt_iff₀ mul_comm TextII.radiusPos

Conclusion "
### 紙の証明
r > 0 とします。アルキメデス性から 1/r より大きな正の整数 n を取れます。両辺に r を掛けて 1 < nr、さらに n で割って 1/n < r を得ます。
"
