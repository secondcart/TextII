import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 22
Title "閉区間の通常の順序は整列順序でない"

Introduction "
閉区間 `[0, 1]` には最小元 0 があります。それでも整列順序と言えない理由を、どの部分集合で示せるでしょうか。
"

/-- 閉区間の通常の順序は整列順序でない。 -/
Statement : ¬ TextII.HasLeastMembers (fun a b : TextII.ClosedInterval => a.val ≤ b.val) := by
  Hint "空でないすべての部分集合に最小元があると仮定しましょう。"
  Hint (hidden := true) "入力例　`intro hw`"
  intro hw
  Hint (strict := true) "正の部分集合が空でないことを示すために、閉区間の右端の所属を用意します。"
  Hint (hidden := true) (strict := true) "入力例　`have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩`"
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  Hint (strict := true) "値と所属の対を一つ作り、正の元の集合の非空性を示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hne : \{x : TextII.ClosedInterval | 0 < x.val}.Nonempty := ⟨⟨1, {h1}⟩, by norm_num⟩`"
  have hne : {x : TextII.ClosedInterval | 0 < x.val}.Nonempty := ⟨⟨1, h1⟩, by norm_num⟩
  Hint (strict := true) "正の元の集合に仮定を適用し、最小元とその性質を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hw} _ {hne} with ⟨m, hm, hmin⟩`"
  rcases hw _ hne with ⟨m, hm, hmin⟩
  Hint "この集合への所属を、実数の値に関する不等式で読み直します。"
  Hint (hidden := true) "入力例　`change 0 < {m}.val at {hm}`"
  change 0 < m.val at hm
  Hint (strict := true) "第21問で、小さい値が閉区間を出ないことを示します。"
  Hint (hidden := true) (strict := true) "入力例　`have hhalf : {m}.val / 2 ∈ Set.Icc (0 : ℝ) 1 := TextII.unitIntervalHalfMem {m} {hm}`"
  have hhalf : m.val / 2 ∈ Set.Icc (0 : ℝ) 1 := TextII.unitIntervalHalfMem m hm
  Hint (strict := true) "正の元の集合に戻るため、さらにどんな不等式が要りますか。"
  Hint (hidden := true) (strict := true) "入力例　`have hpos : (0 : ℝ) < {m}.val / 2 := by linarith`"
  have hpos : (0 : ℝ) < m.val / 2 := by linarith
  Hint (strict := true) "半分の値に所属証明を添えて、比較相手として最小性に渡します。"
  Hint (hidden := true) (strict := true) "入力例　`have hle : {m}.val ≤ {m}.val / 2 := {hmin} ⟨{m}.val / 2, {hhalf}⟩ {hpos}`"
  have hle : m.val ≤ m.val / 2 := hmin ⟨m.val / 2, hhalf⟩ hpos
  Hint "候補の正値性と今の不等式が両立するか確かめましょう。"
  Hint (hidden := true) "入力例　`linarith`"
  linarith

NewTheorem TextII.unitIntervalNotWellOrdered
DisabledTheorem TextII.unitIntervalNotWellOrdered

Conclusion "
### 紙の証明
正の元だけを取った部分集合は 1 を含みます。そこに最小元 `m` があるとすると、正の値 `m.val / 2` も第21問によって閉区間に入ります。これは元の候補より小さく、最小性に矛盾します。区間全体に最小元があるだけでは不十分です。

### 紙で考える課題
第18問で扱った整数を `0, −1, 1, −2, 2, …` の順に並べ直します。第19回の `TextII.intRank` を使ってこの順序を定義し、空でないどの部分集合にも最小元があることを示してください。整列可能定理と第18問はなぜ両立しますか。
"
