import Game.Topics.SetFamilies

World "SetFamilies"
Level 20
Title "正の開区間の共通部分は空"

Introduction "
B_n = (0,1/n) はそれぞれ空ではありませんが、共通部分は空です。0 は最初からどの区間にも属しません。正の x に対して x より小さい半径を選ぶと矛盾します。
"

/-- 正の開区間の共通部分は空。 -/
Statement : (⋂ n, TextII.positiveOpen n) = (∅ : Set ℝ) := by
  Hint "左端が 0 の開区間すべてに残る元があるか、任意の実数で調べます。"
  Hint (hidden := true) "入力例　`ext x`"
  ext x
  Hint "共通部分への所属を、すべての添字についての所属に直します。"
  Hint (hidden := true) "入力例　`rw [Set.mem_iInter]`"
  rw [Set.mem_iInter]
  Hint "すべてに入ることから矛盾を得る向きと、空集合から出発する向きに分けます。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "仮にすべての区間に属する実数があったとします。"
  Hint (hidden := true) "入力例　`intro hall`"
  intro hall
  Hint (strict := true) "全区間への所属を使い、まず添字 1 の区間への所属を記録しましょう。正の添字は自然数の値と正性の証明の組です。"
  Hint (hidden := true) (strict := true) "入力例　`have h1 := {hall} ⟨1, Nat.zero_lt_succ 0⟩`"
  have h1 := hall ⟨1, Nat.zero_lt_succ 0⟩
  Hint "その区間への所属を開区間の不等式に書き換えれば、前半からこの実数が正だと分かります。"
  Hint (hidden := true) "入力例　`rw [TextII.positiveOpen, Set.mem_Ioo] at {h1}`"
  rw [TextII.positiveOpen, Set.mem_Ioo] at h1
  Hint (strict := true) "正の実数だと分かったので、今度はそれより小さな半径をもつ添字を選べます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases TextII.existsRadiusLt {x} {h1}.1 with ⟨n, hn⟩`"
  rcases TextII.existsRadiusLt x h1.1 with ⟨n, hn⟩
  Hint (strict := true) "全称の仮定は、後から選んだこの添字にも使えます。"
  Hint (hidden := true) (strict := true) "入力例　`have hx := {hall} {n}`"
  have hx := hall n
  Hint "二つ目の所属を不等式に直します。今回は右端より小さいという条件に注目します。"
  Hint (hidden := true) "入力例　`change 0 < {x} ∧ {x} < TextII.radius {n} at {hx}`"
  change 0 < x ∧ x < TextII.radius n at hx
  Hint "実数より小さく選んだ半径が、今度は実数より大きくなっています。二つは両立しません。"
  Hint (hidden := true) "入力例　`linarith [{hx}.2]`"
  linarith [hx.2]
  Hint "逆向きの前提は空集合への所属です。"
  Hint (hidden := true) "入力例　`intro hf`"
  intro hf
  Hint "その仮定だけで矛盾します。全区間への所属を一つずつ証明する必要はありません。"
  Hint (hidden := true) "入力例　`exact False.elim {hf}`"
  exact False.elim hf

NewDefinition TextII.positiveOpen
NewTheorem TextII.centeredOpenInter

Conclusion "
### 紙の証明
すべての区間に入る x があれば、添字 1 の区間への所属から x > 0 です。そこで 1/n < x となる正の自然数 n を選べます。ところがその区間への所属から x < 1/n となり矛盾します。最初から存在を仮定し、その仮定から直接矛盾を導くので、排中律は不要です。

### 紙で考える課題
正の自然数 n について、開区間 (0, 1/n) の共通部分と半開区間 (0, 1/n] の共通部分を比べましょう。右端を含めても共通部分が空になるのはなぜですか。
"
