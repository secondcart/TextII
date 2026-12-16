import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 15
Title "無制限な内包を仮定すると普遍集合が得られる"

Introduction "無制限な内包を仮定すると普遍集合が得られる。仮定と目標の意味を一つずつ確かめましょう。"

/-- 無制限な内包を仮定すると普遍集合が得られる。 -/
Statement {U : Type*} (E : U → U → Prop) (h : TextII.Unrestricted E) : ∃ V : U, ∀ x : U, E x V := by
  Hint "すべての対象が満たす条件 x = x を選びます。"
  Hint (hidden := true) "入力例：`rcases h (fun x => x = x) with ⟨V, hV⟩`。変数名は画面に合わせてください。"
  rcases h (fun x => x = x) with ⟨V, hV⟩
  Hint "V を存在命題の証人に選びます。"
  Hint (hidden := true) "入力例：`refine ⟨V, ?_⟩`。変数名は画面に合わせてください。"
  refine ⟨V, ?_⟩
  Hint "任意の対象を取ります。"
  Hint (hidden := true) "入力例：`intro x`。変数名は画面に合わせてください。"
  intro x
  Hint "反射律と同値の逆方向で所属を証明します。"
  Hint (hidden := true) "入力例：`exact (hV x).mpr rfl`。変数名は画面に合わせてください。"
  exact (hV x).mpr rfl


Conclusion "これは内包原理を仮定した場合の帰結であり、普遍集合が無条件に存在するという主張ではありません。\n\n### 証明の流れとLeanの対応\n1. 仮定を分解し、必要な証人や条件を取り出す。 すべての対象が満たす条件 x = x を選びます。 Lean：`rcases h (fun x => x = x) with ⟨V, hV⟩`\n2. 現在のゴールに対応する証明操作を行う。 V を存在命題の証人に選びます。 Lean：`refine ⟨V, ?_⟩`\n3. 仮定を置くか、任意の対象を固定する。 任意の対象を取ります。 Lean：`intro x`\n4. 得られた証明を現在の結論に適用する。 反射律と同値の逆方向で所属を証明します。 Lean：`exact (hV x).mpr rfl`"
