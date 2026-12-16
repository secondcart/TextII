import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 22
Title "閉区間の通常の順序は整列順序でない"

Introduction "
第18ワールドの ClosedInterval を再利用します。閉区間全体の最小元0の存在だけでは整列順序とはいえません。
"

/-- 閉区間の通常の順序は整列順序でない。 -/
Statement : ¬ TextII.HasLeastMembers (fun a b : TextII.ClosedInterval => a.val ≤ b.val) := by
  Hint (strict := true) "閉区間の全ての非空部分集合に最小元があると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro hw`"
  intro hw
  Hint (strict := true) "1 は閉区間に属します。途中で使う `1 ∈ Icc 0 1` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩`"
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  Hint (strict := true) "正の元だけを集めた部分集合は非空です。途中で使う `\{x | 0 < ↑x}.Nonempty` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hne : \{x : TextII.ClosedInterval | 0 < x.val}.Nonempty := ⟨⟨1, {h1}⟩, by norm_num⟩`"
  have hne : {x : TextII.ClosedInterval | 0 < x.val}.Nonempty := ⟨⟨1, h1⟩, by norm_num⟩
  Hint (strict := true) "この部分集合の最小元を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hw} _ {hne} with ⟨m, hm, hmin⟩`"
  rcases hw _ hne with ⟨m, hm, hmin⟩
  Hint (strict := true) "最小元が正であることを明示します。仮定の型を定義の中身で読み替えます。"
  Hint (hidden := true) (strict := true) "入力例　`change 0 < {m}.val at {hm}`"
  change 0 < m.val at hm
  Hint (strict := true) "半分の値も閉区間に入ります。途中で使う `↑{m} / 2 ∈ Icc 0 1` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hhalf : {m}.val / 2 ∈ Set.Icc (0 : ℝ) 1 := TextII.unitIntervalHalfMem {m} {hm}`"
  have hhalf : m.val / 2 ∈ Set.Icc (0 : ℝ) 1 := TextII.unitIntervalHalfMem m hm
  Hint (strict := true) "半分の値は正です。途中で使う `0 < ↑{m} / 2` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hpos : (0 : ℝ) < {m}.val / 2 := by linarith`"
  have hpos : (0 : ℝ) < m.val / 2 := by linarith
  Hint (strict := true) "最小性を正の半分の元に適用します。途中で使う `↑{m} ≤ ↑{m} / 2` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hle : {m}.val ≤ {m}.val / 2 := {hmin} ⟨{m}.val / 2, {hhalf}⟩ {hpos}`"
  have hle : m.val ≤ m.val / 2 := hmin ⟨m.val / 2, hhalf⟩ hpos
  Hint (strict := true) "元の正値性と矛盾します。"
  Hint (hidden := true) (strict := true) "入力例　`linarith`"
  linarith

NewTheorem TextII.unitIntervalHalfMem

Conclusion "
### 紙の証明
閉区間 [0,1] のうち正の元だけを取る。この部分集合は 1 を含むので空でない。どの元を半分にしても同じ部分集合にとどまり、値は小さくなる。よってこの部分集合に最小元はない。
"
