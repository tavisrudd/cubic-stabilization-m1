'use strict';
// The guide is instantiated separately for each split. Numbers are one-based
// plate numbers (the PDF also has a cover). Related plates provide context.
function createGuide($,element,jump,root){
  const related=profile.related;
  const guide=doc+'visual_proof/';
  const model=$('model'),choices=$('choices'),text=$('text');
  let page,step,annotate,typeset;
  function button(label,action){
    const control=element('button',label);
    control.onclick=action;
    choices.append(control);
    return control;
  }
  function plate(n){
    page=n;
    $('plate').href=guide+'guide.pdf#page='+(n+1);
    $('plate').textContent='Guide · plate '+n;
  }
  function browse(n){
    plate(n);
    $('plateExpand').href=$('plate').href;
    const caption=profile.plates[n-1];
    const img=element('img','');
    img.src=guide+'pages/page-'+(n+1)+'.png';
    img.alt=caption;
    const link=element('a','');
    link.href=$('plate').href;link.setAttribute('aria-haspopup','dialog');
    link.append(img);
    model.replaceChildren(link);
    $('caption').textContent=caption;
    $('kind').textContent=n+' / '+profile.plates.length;
  }
  // The spaces as plain text and as the paper writes them, the plate, and the ranks of the blocks in each row.
  // The words of each step are the paper's. reader.json names the equations, and the build adds their passages.
  const stages=[
    ['X','X',3,[[1,2,1]]],
    ['X × P¹','X\\times\\PP^1',9,[[1,2,1],[1,2,1]]],
    ['P⁴','\\PP^4',9,[[1,1,1,1,1]]]
  ];
  const formula=(tex,box)=>window.katex?.render(tex,box,{macros:{...profile.macros},throwOnError:false});
  function diagram(i){
    step=i;
    const [label,tex,n,rows]=stages[i];
    plate(n);
    // Width denotes dimension, not numerical spacing of eigenvalues.
    const svg=document.createElementNS('http://www.w3.org/2000/svg','svg');
    // One row of blocks stands at the middle of two, so the page keeps its height.
    svg.setAttribute('viewBox','0 0 480 172');
    svg.setAttribute('role','img');
    svg.setAttribute('aria-label',label+' · '+rows.map(row=>row.map(rank=>'rank '+rank).join(', ')).join('; '));
    function draw(tag,attrs,content){
      const el=document.createElementNS(svg.namespaceURI,tag);
      for(const [k,v] of Object.entries(attrs))el.setAttribute(k,v);
      if(content)el.textContent=content;
      svg.append(el);
      return el;
    }
    rows.forEach((row,r)=>{
      let x=i===2?20:44;
      const y=rows.length===1?51:8+r*86;
      row.forEach(rank=>{
        const width=i===2?80:rank===2?188:92;
        draw('rect',{x,y,width,height:70,class:rank===2?'counted':'simple'});
        draw('text',{x:x+width/2,y:y+29,class:'rank'},'rank '+rank);
        const label=draw('text',{x:x+width/2,y:y+56},rank===2?'−⅙    −⅚':'—');
        if(rank===2)annotate?.(label,'R_X','sec:cubic-proof');
        x+=width+10;
      });
    });
    model.replaceChildren(svg);
    formula('I_{\\mathrm{exp}}('+tex+')='+rows.flat().filter(rank=>rank===2).length,$('kind'));
    annotate?.($('kind'),'I_{\\mathrm{exp}}','sec:cubic-proof');
    $('caption').textContent='';
    for(const [j,b] of [...choices.children].entries()){
      b.setAttribute('aria-pressed',i===j);
      if(text.children[j])text.children[j].open=i===j;
    }
  }
  function showStages(steps){
    $('figtitle').textContent='Rank-two blocks';
    stages.forEach(([label,tex],i)=>{
      // The buttons name the spaces as the paper does. They alone choose the step, and its text follows.
      const control=button(label,()=>diagram(i));
      control.setAttribute('aria-label',label);
      formula(tex,control);
      if(!steps)return;
      const step=steps[i];
      const item=element('details',''),summary=element('summary',step.title);
      summary.onclick=e=>e.preventDefault();
      summary.tabIndex=-1;
      item.append(summary);
      if(typeset)item.append(typeset(step));
      text.append(item);
    });
    diagram(1);
  }
  function show(key,claim,node){
    $('seeLean').href=url('lean/'+key);
    $('seeLean').textContent=claim.coverage==='fragment'?'Lean fragment ↓':'Conditional deduction in Lean ↓';
    $('status').textContent=node.number+' · '+claim.coverage.replaceAll('_',' ');
    choices.replaceChildren();text.replaceChildren();
    for(const key of ['symbol','form'])delete $('kind').dataset[key];
    $('kind').removeAttribute('aria-label');
    step=null;
    $('plateExpand').hidden=key===firstKey;
    if(key===firstKey){
      showStages(profile.steps);
    }else{
      $('figtitle').textContent='Related guide plate';
      browse(related[key]);
      text.append(element('h3',node.title));
      for(const ref of node.uses)text.append(jump('node/'+ref,nodes[ref].number+' · '+nodes[ref].title+' →'));
    }
  }
  return {show,showStages,identify(fn){annotate=fn},typeset(fn){typeset=fn},save:()=>({page,step}),restore:s=>s.step===null?browse(s.page):diagram(s.step)};
}
