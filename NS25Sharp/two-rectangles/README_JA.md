# NS-P25　Two rectangles, one corner

[英語原稿・本文5頁＋出典1頁](output/pdf/NS25-SHARP.pdf)　[単独で組める LaTeX](NS25-SHARP.tex)　[Lean](lean/NSShort.lean)　[定理文・公理・証明経路](verification/Audit.log)

2026年12月28日に Zenodo でプレプリント v1 として公開した。DOI は [10.5281/zenodo.25705374](https://doi.org/10.5281/zenodo.25705374)。ここにある PDF は公開版と同じファイルである。

## 何を数えるのか

型 $t$ は擬フロベニウス数の個数、$\rho$ は極小表示に必要な関係式の個数である。四生成の数値半群で $t\le\rho-1$ を示す。等号ならすべての Betti 繊維は二つの単項式からなり、並べ替えると $(p_i)=(B_i)$ は $(0,0,0,0)$ または $(0,1,1,1)$ になる。第5頁では基点を指定して等号を判定できる。

1. **第1頁**　各 Betti 繊維で使われない変数を数える。式 (1) により、ある変数を0にすると残る二項式は高々一つになる。
2. **第2頁**　標準単項式を指数の格子点と見る。どの方向にも一歩進めない点が角である。生成元と方向を組にしたタグを各角に割り当てる。図の $x^2z$ の $x$ タグを読むと、高さ1、列 $2-1=1$ まで戻れる。その列にある断面の角は $P$ だけで、そこから真上に進んだ最後の標準点が元の角になる。
3. **第3頁**　初期イデアル $I$ に移ると、元の商 $R/J$ で数えた $t$ 個の角に加えて、余分な角が現れ得る。その場所は $x$ の指数が $a-1$ の最上段に限られる。
4. **第4頁**　最上段の単項式 $x^{a-1}s$ に $x$ を掛けて $x^a$ を $v=y^bz^c$ に置き換える。掛ける前と後で許される $s$ の指数はそれぞれ長方形を作る。右上の一点が残るかどうかを調べればよい。
5. **第5頁**　全 $B_i>0$ では高さが保たれるため等号に届かない。等号の三巡回では、未使用タグがなく、かつ高さが下がる必要がある。

## 式 (2) から式 (5) へ

$q$ は三変数をすべて含む極小生成元数、$W$ は極小生成元の増分、$U$ は未使用タグ数、$N$ は余分な角の数である。生成元から数えたタグの総数は $\rho+W+q-2$、使い道から数えると $t+N+U$ である。ゆえに

$$
\rho-1-t=(1-q-W)+U+N.
$$

第4頁は式 (3) の状況で $q=0$、生き残る折り返しが $vy^p$ の一つだけで、$c=0$ の場合は $w,z$ が純冪の対をなすと仮定する。$S=k[y,z]$ とし、$h$ は $x^{a-1}z^h\in I$ となる最小の指数、$L$ は $z^L\in I$ となる最小の指数とする。$0<h\le L$ かつ $c<L$ である。

| 断面 | 単項式を消す条件 | 標準点の幅と高さ |
|---|---|---|
| 掛ける前 | $A=(I:x^{a-1})\cap S=(y^p,z^h)$ | $p\times h$ |
| 掛けた後 | $C=(I:v)\cap S=(y^p,z^{\min(h,L-c)})$ | $p\times\min(h,L-c)$ |

幅は折り返しの極小性で決まる。高さを下げ得るのは純冪 $z^L$ だけである。実際、右端より手前の混合生成元 $y^iz^j$ に対し反対側の $w^\sigma x^\lambda$ を使って相殺すると、$x^{a-1}z^{j-c}\in J$ となり $j-c\ge h$ を得る。この形なら $\lambda<a$ の場合分けも不要になる。

唯一の候補は $x^{a-1}y^{p-1}z^{h-1}$ である。移動先に残る条件は $h-1<L-c$ だから

$$
N=\mathbf1_{\{c+h\le L\}},\qquad
\rho-1-t=U+\mathbf1_{\{c+h\le L\}}.
$$

この式の適用には上記の仮定が必要になる。$W=0$ のときは式 (2) を使う。三巡回という条件だけで高さの低下は決まらない。

### 図を数値で確認する

| $(w,x,y,z)$ の重み | $x^a\sim v$ | 最上段 → 移動先 | $U$ | $N$ | $(\rho,t)$ |
|---|---|---|---:|---:|---:|
| $(21,15,10,14)$ | $x^2\sim y^3$ | $2\times3\to2\times3$ | 0 | 1 | $(3,1)$ |
| $(11,8,7,9)$ | $x^2\sim yz$ | $2\times2\to2\times1$ | 0 | 0 | $(4,3)$ |

左の例では $x\cdot xyz^2=y^4z^2\ne0$ なので、元の商では $xyz^2$ はソークルに入らない。右の例では $x\cdot xyz=y^2z^2=0$ となって元の商でも角のままである。第2頁の図には独立な例 $I=(x^3,x^2z,xy^2,y^3,z^3)$ を用いた。

## 紙面から Lean をたどる

名前空間は `NSShort`。紙面の幅 $p$ を Lean では `m` と書く。$h,L$ はそれぞれ `Tie.height` と `Tie.zLimit` で定義した。単項式のイデアルへの所属を指数の述語で表し、全指数対での同値性を証明した。紙面のトーリックイデアルや Buchberger の判定そのものの機械化はこのプロジェクトの対象外である。

| 読みたい箇所 | ファイルと定理 |
|---|---|
| タグと個数の恒等式 | [Staircase](lean/NSShort/Staircase.lean) の `staircase_tags`、[Gap](lean/NSShort/Gap.lean) の `gap_identity` |
| 角の候補 | [TopSlice](lean/NSShort/TopSlice.lean) の `Tie.extra_iff` と `Tie.corner_iff` |
| 混合生成元の相殺 | [Mixed](lean/NSShort/Mixed.lean) の `Tie.mixed_opposite` と `Tie.mixed_cancel` |
| 式 (4) | [TwoRectangles](lean/NSShort/TwoRectangles.lean) の `Tie.two_rectangles` |
| 角の位置、個数、式 (5) | [Corner](lean/NSShort/Corner.lean) の `Tie.corner_set`、`Tie.corner_count`、`Tie.gap_by_height`、`Tie.equality_by_height` |
| 正の負荷での強い上界 | [Rectangle](lean/NSShort/Rectangle.lean) の `Tie.no_loss` と `Tie.wrapped_gap`、[Positive](lean/NSShort/Positive.lean) の `positive_bound` |
| 等号と有限判定 | [HeightTest](lean/NSShort/HeightTest.lean) の `CycleFrame.gap`、`cycle_test_iff_height` と `finite_height_test`。[従来の判定](lean/NSShort/FiniteTest.lean) では零負荷の変数を $z$ と呼ぶため、$y,z$ の交換も証明した |

第5頁の新判定は `TestHeight` において余分な角の数や型を入力せずに記述した。`finite_height_test` は任意に指定した基点での必要十分条件である。Lean では同値定理を証明し、具体的な有限列挙は [finite.py](finite.py) で検算した。

## 検証範囲と再現

- [Lean の実行記録](verification/result.json)　Windows 版 Lean 4.34.0-rc1 で22モジュール、全件成功、警告0件。依存先の固定リビジョンを照合し、NS25Lean の既存コンパイル結果58件のハッシュを確認した。依存先は再利用した。コミット 6076cd3 の Lean は、その後 Linux でも Mathlib のキャッシュを使って再ビルドし、`Audit.lean` の出力が空白を除いて一致した。
- [監査用ソース](lean/Audit.lean) と [監査結果](verification/Audit.log)　46定理の公理は `propext`、`Classical.choice`、`Quot.sound` のみ。主定理、強い上界、等号の構造、旧判定、新判定など7件から新しい補題群への依存経路を調べた。
- [前版との照合と PDF 点検](verification/preservation.json)　前版の監査対象26定理の `#check` 出力は空白の正規化後に一致。17の定義・構造はソースが一致。全5頁を画像で点検し、15フォントの埋め込みと [組版ログ](verification/typeset.log) を確認した。この記録の PDF と TeX のハッシュはコミット 6076cd3 の版のもの。
- [検算結果](verification/finite.json)　最大生成元42以下の35,545半群、基点・向きを含む70,440通りで式 (2) を確認。二長方形の仮定に合う5,869通りでは、全正の場合の1,222通りと三巡回の148通りで高さが一致し、三巡回の4,499通りで低下した。生成元、図の点、角の集合、式 (5)、等号判定を個別に照合した。

別の環境では [lean-toolchain](lean/lean-toolchain) と [lake-manifest.json](lean/lake-manifest.json) で指定した依存先が必要になる。次のコマンドはこのフォルダから実行する。

~~~text
cd lean
lake build
lake env lean -DrelaxedAutoImplicit=false Audit.lean
cd ..
python -B finite.py 42
tectonic --untrusted -r 1 NS25-SHARP.tex
~~~

組版は Tectonic 0.17.0 の v33 バンドルで行った。上の組版コマンドは現在のフォルダに PDF を生成する。収録版は `output/pdf/` にある。`SHA256SUMS` でこのフォルダ内のファイルを確認できる。

このブランチは5頁短稿と対応する Lean 証明を収めている。2026年12月28日の改訂で、著者名、出典と検証範囲と AI 利用をまとめた第6頁、参考文献を加え、第3頁の理由の書き方を1か所直した。定理、番号付きの式、Lean はコミット 6076cd3 から変えていない。109頁版や H1 付録、既存のリリースに変更はない。
