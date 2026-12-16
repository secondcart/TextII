import Game.Topics.ImagesPreimages

open Set

World "ImagesPreimages"
Level 38
Title "総仕上げ：全単射なら二つの操作で元に戻る"

Introduction "これまでに証明した二つの一般定理を全単射に適用します。"

/-- 総仕上げ：全単射なら二つの操作で元に戻る。 -/
Statement {α β : Type*} (f : α → β) (hf : Function.Bijective f) (S : Set α) (T : Set β) : f ⁻¹' (f '' S) = S ∧ f '' (f ⁻¹' T) = T := by
  Hint "二つの集合の等号を別々に証明します。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "全単射の単射性を使い、像の逆像が元に戻ることを示します。"
  Hint (hidden := true) "入力例：`exact TextII.preimageImageOfInjective f hf.1 S`。変数名は画面に合わせてください。"
  exact TextII.preimageImageOfInjective f hf.1 S
  Hint "全単射の全射性を使い、逆像の像が元に戻ることを示します。"
  Hint (hidden := true) "入力例：`exact TextII.imagePreimageOfSurjective f hf.2 T`。変数名は画面に合わせてください。"
  exact TextII.imagePreimageOfSurjective f hf.2 T

NewTheorem TextII.preimageImageOfInjective TextII.imagePreimageOfSurjective TextII.imagePreimageEqInterRange TextII.injectiveOfPreimageImage TextII.preimageEqInverseImage TextII.preimageUnion TextII.preimageInter TextII.preimageCompl TextII.preimageDiff TextII.imageUnion TextII.imageInterOfInjective TextII.imageInterCounterexample TextII.preimageImageCounterexample TextII.imagePreimageCounterexample TextII.squareImageExample TextII.squarePreimageExample

Conclusion "像と逆像の定義、集合演算、単射性・全射性の関係を確認しました。次は合成と単射・全射に進みます。\n\n### 証明の流れとLeanの対応\n1. 結論を構成する条件を個別に示す。 二つの集合の等号を別々に証明します。 Lean：`constructor`\n2. 得られた証明を現在の結論に適用する。 全単射の単射性を使い、像の逆像が元に戻ることを示します。 Lean：`exact TextII.preimageImageOfInjective f hf.1 S`\n3. 得られた証明を現在の結論に適用する。 全単射の全射性を使い、逆像の像が元に戻ることを示します。 Lean：`exact TextII.imagePreimageOfSurjective f hf.2 T`"
