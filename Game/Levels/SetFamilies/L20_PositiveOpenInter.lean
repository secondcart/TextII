import Game.Topics.SetFamilies

World "SetFamilies"
Level 20
Title "正の開区間の共通部分は空"

Introduction "
B_n = (0,1/n) はそれぞれ空ではありませんが、共通部分は空です。0 は最初からどの区間にも属しません。正の x に対して x より小さい半径を選ぶと矛盾します。
"

/-- 正の開区間の共通部分は空。 -/
Statement : (⋂ n, TextII.positiveOpen n) = (∅ : Set ℝ) := by
  Hint (strict := true) "左端が 0 の開区間すべてに残る元があるか、任意の実数で調べます。"
  Hint (hidden := true) (strict := true) "入力例　`ext x`"
  ext x
  Hint (strict := true) "共通部分への所属を、すべての添字についての所属に直します。"
  Hint (hidden := true) (strict := true) "入力例　`rw [Set.mem_iInter]`"
  rw [Set.mem_iInter]
  Hint (strict := true) "すべてに入ることから矛盾を得る向きと、空集合から出発する向きに分けます。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "仮にすべての区間に属する実数があったとします。"
  Hint (hidden := true) (strict := true) "入力例　`intro hall`"
  intro hall
  Hint (strict := true) "その実数が正だと知るために、一つだけ区間が必要です。0 より大きい添字を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`rcases TextII.existsPositiveIndexGt 0 with ⟨k, hk⟩`"
  rcases TextII.existsPositiveIndexGt 0 with ⟨k, hk⟩
  Hint (strict := true) "すべての区間に入るという仮定を、選んだ添字に使います。"
  Hint (hidden := true) (strict := true) "入力例　`have h1 := {hall} {k}`"
  have h1 := hall k
  Hint (strict := true) "左端が 0 なので、所属条件の前半からこの実数が正だと分かります。"
  Hint (hidden := true) (strict := true) "入力例　`change 0 < {x} ∧ {x} < TextII.radius {k} at {h1}`"
  change 0 < x ∧ x < TextII.radius k at h1
  Hint (strict := true) "正の実数だと分かったので、今度はそれより小さな半径をもつ添字を選べます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases TextII.existsRadiusLt {x} {h1}.1 with ⟨n, hn⟩`"
  rcases TextII.existsRadiusLt x h1.1 with ⟨n, hn⟩
  Hint (strict := true) "全称の仮定は、後から選んだこの添字にも使えます。"
  Hint (hidden := true) (strict := true) "入力例　`have hx := {hall} {n}`"
  have hx := hall n
  Hint (strict := true) "二つ目の所属を不等式に直します。今回は右端より小さいという条件に注目します。"
  Hint (hidden := true) (strict := true) "入力例　`change 0 < {x} ∧ {x} < TextII.radius {n} at {hx}`"
  change 0 < x ∧ x < TextII.radius n at hx
  Hint (strict := true) "実数より小さく選んだ半径が、今度は実数より大きくなっています。二つは両立しません。"
  Hint (hidden := true) (strict := true) "入力例　`linarith [{hx}.2]`"
  linarith [hx.2]
  Hint (strict := true) "逆向きの前提は空集合への所属です。"
  Hint (hidden := true) (strict := true) "入力例　`intro hf`"
  intro hf
  Hint (strict := true) "その仮定だけで矛盾します。全区間への所属を一つずつ証明する必要はありません。"
  Hint (hidden := true) (strict := true) "入力例　`exact False.elim {hf}`"
  exact False.elim hf

NewDefinition TextII.positiveOpen
NewTheorem TextII.centeredOpenInter

Conclusion "
### 紙の証明
すべての区間に入る x があれば、まず x > 0 です。そこで 1/n < x となる正の自然数 n を選べます。ところがその区間への所属から x < 1/n となり矛盾します。
"
